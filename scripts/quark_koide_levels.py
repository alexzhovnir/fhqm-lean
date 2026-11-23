#!/usr/bin/env python3
"""Hypothesis registered 2026-11-23 (post hoc, weak): at the electroweak scale the Koide ratios are

    charged leptons Q = 2/3,   down quarks Q = 3/4,   up quarks Q = 8/9,

i.e. Q = (n + 5) / (3 n) for n = 5, 4, 3, or "degrees of freedom" nu = 2/(3Q - 1) = 2, 8/5, 6/5.

Inputs: PDG 2024 quark masses run to M_Z with Huang-Zhou (arXiv:2009.04851) factors, as in
quark_angles.py; scale dependence from their Table 2. Monte Carlo errors. Standard library only.
"""
import math, random, statistics
from fractions import Fraction

PDG = {"u": (2.16, 0.07), "d": (4.70, 0.07), "s": (93.5, 0.8), "c": (1273.0, 4.6), "b": (4183.0, 7.0), "t": (172570.0, 290.0)}
F = {"u": (1.23 / 2.16, 0.015), "d": (2.67 / 4.67, 0.015), "s": (53.16 / 93.0, 0.015),
     "c": (620 / 1270, 0.022), "b": (2839 / 4180, 0.008), "t": (168260 / 172400, 0.0045)}
HZ = {"M_Z": ((1.23, 620, 168260), (2.67, 53.16, 2839)), "M_t": ((1.18, 594, 161980), (2.56, 50.90, 2702)),
      "1e5 GeV": ((0.86, 435, 123770), (1.88, 37.47, 1908)), "1e12 GeV": ((0.56, 283, 85070), (1.24, 24.76, 1194))}


def koide(v):
    return sum(v) / sum(math.sqrt(x) for x in v) ** 2


def solve_middle(light, heavy, target):
    lo, hi = light, heavy
    for _ in range(200):
        mid = math.sqrt(lo * hi)
        if koide((light, mid, heavy)) > target:
            lo = mid
        else:
            hi = mid
    return lo


def main(n=100000, seed=4):
    rng = random.Random(seed)
    qu, qd, cs, ss = [], [], [], []
    for _ in range(n):
        light = rng.gauss(1, 0.015)
        m = {k: rng.gauss(v, s) * F[k][0] * (light if k in "uds" else rng.gauss(1, F[k][1])) for k, (v, s) in PDG.items()}
        qu.append(koide((m["u"], m["c"], m["t"]))); qd.append(koide((m["d"], m["s"], m["b"])))
        cs.append(m["c"]); ss.append(m["s"])
    mu, su, md, sd = statistics.fmean(qu), statistics.pstdev(qu), statistics.fmean(qd), statistics.pstdev(qd)
    print(f"at M_Z:  Q(u,c,t) = {mu:.4f} +/- {su:.4f}   (8/9 = {8/9:.4f}: {(mu - 8/9)/su:+.1f} sigma)")
    print(f"         Q(d,s,b) = {md:.4f} +/- {sd:.4f}   (3/4 = 0.7500: {(md - 0.75)/sd:+.1f} sigma)")
    mz = {k: v * F[k][0] for k, (v, _) in PDG.items()}
    c_pred = solve_middle(mz["u"], mz["t"], 8 / 9); s_pred = solve_middle(mz["d"], mz["b"], 3 / 4)
    print(f"predicted m_c(M_Z) = {c_pred:.1f} MeV (now {statistics.fmean(cs):.1f} +/- {statistics.pstdev(cs):.1f});  "
          f"m_s(M_Z) = {s_pred:.2f} MeV (now {statistics.fmean(ss):.2f} +/- {statistics.pstdev(ss):.2f})")
    print("scale dependence (Huang-Zhou central values):")
    for k, (u, d) in HZ.items():
        print(f"   {k:9s} Q_up = {koide(u):.4f}   Q_down = {koide(d):.4f}")
    # look-elsewhere: both ratios within the observed pulls of some fraction with denominator <= 9
    fr = sorted({float(Fraction(p, q)) for q in range(2, 10) for p in range(1, q) if 1 / 3 < p / q < 1})
    pu, pd = abs(mu - 8 / 9) / su, abs(md - 0.75) / sd
    hits = 0
    for _ in range(200000):
        a, b = rng.uniform(1 / 3, 1), rng.uniform(1 / 3, 1)
        if any(abs(a - f) <= pu * su for f in fr) and any(abs(b - f) <= pd * sd for f in fr):
            hits += 1
    print(f"chance that two random ratios both sit this close to a fraction with denominator <= 9: {hits / 200000:.3f}")


if __name__ == "__main__":
    main()
