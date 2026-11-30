#!/usr/bin/env python3
"""Pre-registered test: three-fold angles of quark triples vs simple multiples of 2/27.

Hypotheses fixed before running (2026-11-23):
  H1 ("harmonic"):     theta(u,c,t) = 2/27 = (2/9)/3,  theta(d,s,b) = 1/9 = (2/9)/2
  H2 (Zenczykowski):   theta(u,c,t) = 2/27,            theta(d,s,b) = 4/27     (arXiv:1210.4125)
where sqrt(m_k) = M (1 + a cos(theta + 2 pi k / 3)).

Inputs (read from the sources, not from memory):
  PDG 2024 summary tables: m_u, m_d, m_s (MS-bar, 2 GeV), m_c(m_c), m_b(m_b), m_t (direct).
  Huang & Zhou, PRD 103 (2021) 016010 / arXiv:2009.04851, Tables 2-3: running masses at M_Z
  (full SM). Their light-quark inputs are older; we therefore take only their running FACTORS
  m(M_Z)/m(input scale) and apply them to the PDG 2024 inputs, with a running-factor uncertainty
  (their top-quark input is the pole mass M_t = 172.4 GeV).
  theta here is computed with the fitted amplitude a (not assuming a = sqrt 2).
Monte Carlo error propagation; standard library only.
"""
import math, random, statistics

PDG = {"u": (2.16, 0.07), "d": (4.70, 0.07), "s": (93.5, 0.8),
       "c": (1273.0, 4.6), "b": (4183.0, 7.0), "t": (172570.0, 290.0)}
# Huang-Zhou: value at M_Z (full SM) / their input value, and assumed relative uncertainty of the factor
HZ_FACTOR = {"u": (1.23 / 2.16, 0.015), "d": (2.67 / 4.67, 0.015), "s": (53.16 / 93.0, 0.015),
             "c": (620.0 / 1270.0, 0.022), "b": (2839.0 / 4180.0, 0.008), "t": (168260.0 / 172400.0, 0.0045)}
HZ_LEPTONS_MZ = {"e": (0.48307, 0.00045), "mu": (101.766, 0.023), "tau": (1728.56, 0.28)}
PDG_LEPTONS = {"e": (0.51099895, 1.5e-10), "mu": (105.6583755, 2.3e-6), "tau": (1776.93, 0.09)}


def theta_q(vals):
    x = [math.sqrt(v) for v in vals]
    m = sum(x) / 3
    d = [xi / m - 1 for xi in x]
    a = math.sqrt(2 / 3 * sum(di * di for di in d))
    q = sum(vals) / (3 * m) ** 2
    return math.acos(max(d) / a), q


def sample(rng, scale):
    light = rng.gauss(1.0, HZ_FACTOR["u"][1])  # u, d, s run with one common factor
    out = {}
    for k, (v, s) in PDG.items():
        m = rng.gauss(v, s)
        if scale == "MZ":
            f, df = HZ_FACTOR[k]
            m *= f * (light if k in "uds" else rng.gauss(1.0, df))
        out[k] = m
    return out


def run(scale, n=200000, seed=3):
    rng = random.Random(seed)
    res = {"u,c,t": [], "d,s,b": []}
    for _ in range(n):
        m = sample(rng, scale)
        res["u,c,t"].append(theta_q((m["u"], m["c"], m["t"])))
        res["d,s,b"].append(theta_q((m["d"], m["s"], m["b"])))
    return res


def report(scale, label):
    res = run(scale)
    print(f"== {label}")
    for trip, targets in (("u,c,t", (("2/27", 2 / 27),)), ("d,s,b", (("1/9", 1 / 9), ("4/27", 4 / 27)))):
        th = [t for t, _ in res[trip]]; q = [x for _, x in res[trip]]
        mth, sth = statistics.fmean(th), statistics.pstdev(th)
        pulls = ",  ".join(f"{name}: {(mth - val) / sth:+.1f} sigma" for name, val in targets)
        print(f"   theta({trip}) = {mth:.5f} +/- {sth:.5f}   [{pulls}]   Q = {statistics.fmean(q):.4f} +/- {statistics.pstdev(q):.4f}")


def leptons(table, label):
    vals = [table[k][0] for k in ("e", "mu", "tau")]
    th, q = theta_q(vals)
    print(f"   leptons {label}: theta = {th:.6f} (2/9 = {2/9:.6f}, rel. dev. {th/(2/9)-1:+.1e}),  "
          f"Q = {q:.6f} (2/3: {q-2/3:+.1e})")


if __name__ == "__main__":
    report("PDG", "PDG 2024 masses at their conventional (different) scales")
    report("MZ", "all quark masses run to the common scale M_Z (Huang-Zhou factors)")
    print("== charged leptons")
    leptons(PDG_LEPTONS, "pole masses      ")
    leptons(HZ_LEPTONS_MZ, "running, at M_Z  ")
