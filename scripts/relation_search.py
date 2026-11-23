#!/usr/bin/env python3
"""Honest search for simple relations among particle masses, with look-elsewhere control.

For each class of formulas we find the best "hit" on the real masses and compare it with the
best hit of the SAME search on random mass sets (log-uniform between m_e and m_t, same relative
uncertainties). A hit is scored in bits: gain = log2(prior_range / max(|deviation|, sigma)).

Classes:
  ratio_frac : m_i / m_j = p / q,                 1 <= p, q <= 20
  ratio_const: m_i / m_j = phi^a * pi^b * 2^c * 3^d,  |a|,|b|,|c|,|d| <= 3 (half-integer steps)
  koide      : (m_i+m_j+m_k) / (sqrt m_i + sqrt m_j + sqrt m_k)^2 = p / q,  q <= 12
  theta      : three-fold angle of a triple, sqrt m_k = M (1 + a cos(theta + 2 pi k/3)),
               theta = p/q (q <= 12) or theta = pi p/q (q <= 24)
  koide_and_theta: both of the above for the SAME triple (score = the weaker of the two)
  power_product: m_i^a * m_j^b * m_k^c = 1 with small integers, a + b + c = 0, |a|,|b|,|c| <= 3
               (e.g. geometric means)
  sum_rule   : m_i + m_j = m_k   or   m_i^2 + m_j^2 = m_k^2
  dimless_frac / dimless_const: a dimensionless observable (mixing angles, couplings,
               neutrino Delta m^2 ratio) = p/q  or  = phi^a pi^b 2^c 3^d
  mix_mass   : sin(mixing angle) = (m_i / m_j)^(1/2)  or  = m_i / m_j

Masses in MeV. Masses, CKM parameters, 1/alpha, sin^2(theta_W) and alpha_s were checked on
2026-11-23 against the PDG 2024 summary tables and reviews (pdg.lbl.gov/2024). The neutrino
(PMNS, Delta m^2) numbers were checked against NuFIT 6.0 (arXiv:2410.05380, Table 1, NO, IC19
without SK-atm variant; the other variant has sin^2 theta23 = 0.470). Quark masses are MS-bar at their conventional
scales (not a common scale). Standard library only.

Run:  python3 scripts/relation_search.py [--trials 300] [--seed 1] [--selftest]
"""
import argparse, bisect, itertools, math, random
from fractions import Fraction

MASSES = {  # name: (value, sigma)
    "e": (0.51099895000, 1.5e-10), "mu": (105.6583755, 2.3e-6), "tau": (1776.93, 0.09),
    "u": (2.16, 0.07), "d": (4.70, 0.07), "s": (93.5, 0.8),
    "c": (1273.0, 4.6), "b": (4183.0, 7.0), "t": (172570.0, 290.0),
    "W": (80369.2, 13.3), "Z": (91188.0, 2.0), "H": (125200.0, 110.0),
}
# Dimensionless observables: name: (value, sigma, prior_lo, prior_hi)  (log-uniform prior).
# CKM, 1/alpha, sin2 thetaW, alpha_s: PDG 2024 (checked). PMNS and dm^2: NuFIT 6.0 (checked).
DIMLESS = {
    "CKM s12": (0.22501, 0.00068, 1e-3, 1.0), "CKM s23": (0.04183, 0.00079, 1e-3, 1.0),
    "CKM s13": (0.003732, 0.000090, 1e-3, 1.0), "CKM delta/pi": (1.147 / math.pi, 0.026 / math.pi, 1e-2, 2.0),
    "PMNS s12^2": (0.307, 0.012, 1e-3, 1.0), "PMNS s23^2": (0.56, 0.02, 1e-3, 1.0),
    "PMNS s13^2": (0.02195, 0.0006, 1e-3, 1.0),
    "dm21/dm31": (7.49e-5 / 2.534e-3, 0.0008, 1e-3, 1.0),
    "1/alpha": (137.035999084, 2.1e-8, 10.0, 1000.0), "sin2 thetaW": (0.23129, 0.00004, 1e-3, 1.0),
    "alpha_s(MZ)": (0.1180, 0.0009, 1e-3, 1.0),
}
MIX_SIN = {  # sines of the six mixing angles: (value, sigma)
    "CKM s12": (0.22501, 0.00068), "CKM s23": (0.04183, 0.00079), "CKM s13": (0.003732, 0.000090),
    "PMNS s12": (math.sqrt(0.307), 0.012 / (2 * math.sqrt(0.307))),
    "PMNS s23": (math.sqrt(0.56), 0.02 / (2 * math.sqrt(0.56))),
    "PMNS s13": (math.sqrt(0.02195), 0.0006 / (2 * math.sqrt(0.02195))),
}
PHI = (1 + 5 ** 0.5) / 2
POWER_COEFS = [c for c in itertools.product(range(-3, 4), repeat=3)
               if sum(c) == 0 and 0 not in c and c[0] > 0
               and math.gcd(math.gcd(abs(c[0]), abs(c[1])), abs(c[2])) == 1]
THETA_CONSTS = sorted(
    {(float(Fraction(p, q)), f"{Fraction(p, q)}") for q in range(1, 13) for p in range(1, 2 * q)
     if 0 < p / q < math.pi / 3} |
    {(math.pi * p / q, f"pi*{Fraction(p, q)}") for q in range(1, 25) for p in range(1, q)
     if 0 < p / q < 1 / 3})
THETA_KEYS = [c[0] for c in THETA_CONSTS]


def brannen_theta(vals):
    """Three-fold angle in [0, pi/3] of sqrt-masses: x_k = M (1 + a cos(theta + 2 pi k/3))."""
    x = [math.sqrt(v) for v in vals]
    m = sum(x) / 3
    d = [xi / m - 1 for xi in x]
    a = math.sqrt(2 / 3 * sum(di * di for di in d))
    return math.acos(max(-1.0, min(1.0, max(d) / a)))


def theta_sigma(vals, sigs):
    s = 0.0
    for i in range(3):
        hi = list(vals); hi[i] += sigs[i]
        s += (brannen_theta(hi) - brannen_theta(vals)) ** 2
    return math.sqrt(s)


def build_frac_consts(nmax=20):
    vals = {}
    for p in range(1, nmax + 1):
        for q in range(1, nmax + 1):
            f = Fraction(p, q)
            vals.setdefault(math.log(f), f"{f.numerator}/{f.denominator}")
    return sorted(vals.items())


def build_alg_consts(emax=3):
    steps = [k / 2 for k in range(-2 * emax, 2 * emax + 1)]
    vals = {}
    for a, b, c, d in itertools.product(steps, repeat=4):
        if a == b == c == d == 0:
            continue
        x = a * math.log(PHI) + b * math.log(math.pi) + c * math.log(2) + d * math.log(3)
        vals.setdefault(round(x, 12), f"phi^{a:g} pi^{b:g} 2^{c:g} 3^{d:g}")
    return sorted(vals.items())


def nearest(consts, keys, x):
    i = bisect.bisect(keys, x)
    best = None
    for j in (i - 1, i):
        if 0 <= j < len(keys):
            d = abs(x - keys[j])
            if best is None or d < best[0]:
                best = (d, consts[j][1])
    return best


def koide_q(a, b, c):
    return (a + b + c) / (math.sqrt(a) + math.sqrt(b) + math.sqrt(c)) ** 2


def koide_sigma(vals, sigs):
    s = 0.0
    for i in range(3):
        hi = list(vals); hi[i] += sigs[i]
        s += (koide_q(*hi) - koide_q(*vals)) ** 2
    return math.sqrt(s)


KOIDE_FRACS = sorted({Fraction(p, q) for q in range(2, 13) for p in range(1, q)
                      if Fraction(1, 3) < Fraction(p, q) < 1})
KOIDE_KEYS = [float(f) for f in KOIDE_FRACS]


def search(masses, frac_c, alg_c, dimless=None, mix=None):
    """Return {class: sorted list of (gain_bits, pull, description)}."""
    dimless = DIMLESS if dimless is None else dimless
    mix = MIX_SIN if mix is None else mix
    names = list(masses)
    lrange = 2 * math.log(max(v for v, _ in masses.values()) / min(v for v, _ in masses.values()))
    out = {"ratio_frac": [], "ratio_const": [], "koide": [], "theta": [], "koide_and_theta": [], "power_product": [], "sum_rule": [],
           "dimless_frac": [], "dimless_const": [], "mix_mass": []}
    fk = [k for k, _ in frac_c]; ak = [k for k, _ in alg_c]
    for i, j in itertools.combinations(names, 2):
        (mi, si), (mj, sj) = masses[i], masses[j]
        x = math.log(mi / mj); sx = math.hypot(si / mi, sj / mj)
        for cls, consts, keys in (("ratio_frac", frac_c, fk), ("ratio_const", alg_c, ak)):
            for sign in (1, -1):
                d, label = nearest(consts, keys, sign * x)
                gain = math.log2(lrange / max(d, sx))
                pair = f"{i}/{j}" if sign == 1 else f"{j}/{i}"
                out[cls].append((gain, d / sx, f"{pair} = {label}"))
    for trip in itertools.combinations(names, 3):
        vals = [masses[n][0] for n in trip]; sigs = [masses[n][1] for n in trip]
        q = koide_q(*vals); sq = koide_sigma(vals, sigs)
        i = bisect.bisect(KOIDE_KEYS, q)
        own = []
        for j in (i - 1, i):
            if 0 <= j < len(KOIDE_KEYS):
                d = abs(q - KOIDE_KEYS[j])
                gain = math.log2((2 / 3) / max(d, sq))
                own.append((gain, d / sq, f"Q({','.join(trip)}) = {KOIDE_FRACS[j]}"))
        out["koide"].extend(own)
        for c in POWER_COEFS:
            x = sum(ci * math.log(v) for ci, v in zip(c, vals))
            sx = math.sqrt(sum((ci * sg / v) ** 2 for ci, v, sg in zip(c, vals, sigs)))
            out["power_product"].append((math.log2(lrange / max(abs(x), sx)), abs(x) / sx,
                                         " * ".join(f"{n}^{ci}" for n, ci in zip(trip, c)) + " = 1"))
        th = brannen_theta(vals); st = theta_sigma(vals, sigs)
        d, label = nearest(THETA_CONSTS, THETA_KEYS, th)
        g_th = math.log2((math.pi / 3) / max(d, st))
        out["theta"].append((g_th, d / st, f"theta({','.join(trip)}) = {label}"))
        g_q, pull_q, desc_q = max(own)
        out["koide_and_theta"].append((min(g_q, g_th), max(pull_q, d / st),
                                       f"{desc_q}  and  theta = {label}"))
        order = sorted(range(3), key=lambda k: vals[k])
        (a, sa), (b, sb), (c, sc) = [(vals[k], sigs[k]) for k in order]
        na, nb, nc = [trip[k] for k in order]
        for pw, tag in ((1, ""), (2, "^2")):
            x = math.log((a ** pw + b ** pw) / c ** pw)
            sx = pw * math.sqrt((sa * a ** (pw - 1)) ** 2 + (sb * b ** (pw - 1)) ** 2) / (a ** pw + b ** pw)
            sx = math.hypot(sx, pw * sc / c)
            out["sum_rule"].append((math.log2(lrange / max(abs(x), sx)), abs(x) / sx,
                                    f"{na}{tag} + {nb}{tag} = {nc}{tag}"))
    for name, (val, sig, lo, hi) in dimless.items():
        x = math.log(val); sx = sig / val; rng_ = math.log(hi / lo)
        for cls, consts, keys in (("dimless_frac", frac_c, fk), ("dimless_const", alg_c, ak)):
            d, label = nearest(consts, keys, x)
            out[cls].append((math.log2(rng_ / max(d, sx)), d / sx, f"{name} = {label}"))
    for name, (val, sig) in mix.items():
        x = math.log(val)
        for i, j in itertools.permutations(names, 2):
            (mi, si), (mj, sj) = masses[i], masses[j]
            if mi >= mj:
                continue
            for pw, tag in ((0.5, "sqrt"), (1.0, "")):
                y = pw * math.log(mi / mj)
                sx = math.hypot(sig / val, pw * math.hypot(si / mi, sj / mj))
                d = abs(x - y)
                out["mix_mass"].append((math.log2(math.log(1e3) / max(d, sx)), d / sx,
                                        f"{name} = {tag}({i}/{j})"))
    for v in out.values():
        v.sort(reverse=True)
    return out


def random_dimless(rng):
    return {n: ((v := math.exp(rng.uniform(math.log(lo), math.log(hi)))), v * s / val, lo, hi)
            for n, (val, s, lo, hi) in DIMLESS.items()}


def random_mix(rng):
    return {n: ((v := math.exp(rng.uniform(math.log(1e-3), 0.0))), v * s / val)
            for n, (val, s) in MIX_SIN.items()}


def random_masses(rng):
    lo = math.log(MASSES["e"][0]); hi = math.log(MASSES["t"][0])
    return {n: ((m := math.exp(rng.uniform(lo, hi))), m * s / v) for n, (v, s) in MASSES.items()}


def selftest(frac_c, alg_c):
    m = dict(MASSES)
    m["tau"] = (m["mu"][0] * 17, m["mu"][0] * 17 * 1e-6)        # planted: tau/mu = 17
    res = search(m, frac_c, alg_c)
    assert "tau/mu = 17/1" in res["ratio_frac"][0][2], res["ratio_frac"][0]
    res = search(MASSES, frac_c, alg_c)
    assert res["koide"][0][2] == "Q(e,mu,tau) = 2/3", res["koide"][0]
    print("selftest OK: planted ratio recovered; Koide(e,mu,tau)=2/3 is the top Koide-class hit")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--trials", type=int, default=300)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--selftest", action="store_true")
    args = ap.parse_args()
    frac_c, alg_c = build_frac_consts(), build_alg_consts()
    if args.selftest:
        selftest(frac_c, alg_c); return
    real = search(MASSES, frac_c, alg_c)
    rng = random.Random(args.seed)
    null = {k: [] for k in real}
    for _ in range(args.trials):
        r = search(random_masses(rng), frac_c, alg_c, random_dimless(rng), random_mix(rng))
        for k in r:
            null[k].append(r[k][0][0])
    print(f"constants: {len(frac_c)} fractions, {len(alg_c)} phi/pi/2/3 monomials, "
          f"{len(KOIDE_FRACS)} Koide fractions; null trials: {args.trials}\n")
    for k in real:
        ns = sorted(null[k]); best = real[k][0][0]
        p = sum(1 for x in ns if x >= best) / len(ns)
        print(f"== class {k}")
        print(f"   random data, best hit: median {ns[len(ns)//2]:.1f} bits, "
              f"95% {ns[int(0.95*len(ns))]:.1f}, max {ns[-1]:.1f}")
        print(f"   real data,   best hit: {best:.1f} bits  ->  fraction of random sets at least "
              f"as good: {p:.3f}" + ("  (< 1/%d)" % len(ns) if p == 0 else ""))
        for gain, pull, desc in real[k][:5]:
            print(f"      {gain:5.1f} bits  dev = {pull:8.1f} sigma   {desc}")
        print()


if __name__ == "__main__":
    main()
