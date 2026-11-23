#!/usr/bin/env python3
"""Honest search for simple relations among particle masses, with look-elsewhere control.

For each class of formulas we find the best "hit" on the real masses and compare it with the
best hit of the SAME search on random mass sets (log-uniform between m_e and m_t, same relative
uncertainties). A hit is scored in bits: gain = log2(prior_range / max(|deviation|, sigma)).

Classes:
  ratio_frac : m_i / m_j = p / q,                 1 <= p, q <= 20
  ratio_const: m_i / m_j = phi^a * pi^b * 2^c * 3^d,  |a|,|b|,|c|,|d| <= 3 (half-integer steps)
  koide      : (m_i+m_j+m_k) / (sqrt m_i + sqrt m_j + sqrt m_k)^2 = p / q,  q <= 12

Masses in MeV. Central values and uncertainties are PDG-2024-like numbers entered from memory:
VERIFY against the PDG tables before quoting. Quark masses are MS-bar at their conventional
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
PHI = (1 + 5 ** 0.5) / 2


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


def search(masses, frac_c, alg_c):
    """Return {class: sorted list of (gain_bits, pull, description)}."""
    names = list(masses)
    lrange = 2 * math.log(max(v for v, _ in masses.values()) / min(v for v, _ in masses.values()))
    out = {"ratio_frac": [], "ratio_const": [], "koide": []}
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
        for j in (i - 1, i):
            if 0 <= j < len(KOIDE_KEYS):
                d = abs(q - KOIDE_KEYS[j])
                gain = math.log2((2 / 3) / max(d, sq))
                out["koide"].append((gain, d / sq, f"Q({','.join(trip)}) = {KOIDE_FRACS[j]}"))
    for v in out.values():
        v.sort(reverse=True)
    return out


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
        r = search(random_masses(rng), frac_c, alg_c)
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
