"""How likely are two 'exact' regularities among three masses by chance?

Procedure fixed in the pre-registration log, section 11, before this script was run.
Level 1: R = sum m^p / (sum m^q)^(p/q) for exponent pairs p > q; targets = simple fractions.
Level 2: Brannen's angle of the triple; targets = simple fractions in radians, in units of pi, in turns.
Standard library only.  Run: python3 scripts/koide_chance.py
"""
import bisect
import math
import random
from fractions import Fraction

ME, MMU, MTAU = 0.51099895, 105.6583755, 1776.93
TOL1, TOL2 = 7e-6, 6.3e-6


def fractions_upto(den, lo, hi):
    out = sorted({float(Fraction(a, b)) for b in range(1, den + 1) for a in range(1, 4 * b) if lo < a / b < hi})
    return out


def nearest(sorted_vals, x):
    i = bisect.bisect_left(sorted_vals, x)
    best = 9.0
    for j in (i - 1, i):
        if 0 <= j < len(sorted_vals):
            best = min(best, abs(sorted_vals[j] - x))
    return best


def level1(m, pairs, targets):
    best = 9.0
    for p, q in pairs:
        r = sum(v**p for v in m) / sum(v**q for v in m) ** (p / q)
        best = min(best, nearest(targets, r))
    return best


def angle(m):
    x = [math.sqrt(v) for v in m]
    a = sum(x) / 3
    d = [v / a - 1 for v in x]
    r = math.sqrt(2 / 3 * sum(t * t for t in d))
    return math.acos(max(-1.0, min(1.0, max(d) / r)))


def level2(m, targets):
    return nearest(targets, angle(m))


def sample(rng, span=5.0):
    lo = rng.uniform(0, span)
    width = rng.uniform(1.0, span)          # largest / smallest between 10 and 10^span
    a, c = lo, lo + width
    b = rng.uniform(a, c)
    return (10**a, 10**b, 10**c)


def run(expo, den, n, seed=7):
    pairs = [(p, q) for p in expo for q in expo if p > q]
    t1 = fractions_upto(den, 0.0, 1.0)
    t2 = sorted(set(fractions_upto(den, 0.0, math.pi / 3) + [math.pi * v for v in fractions_upto(den, 0.0, 1 / 3)]
                    + [2 * math.pi * v for v in fractions_upto(den, 0.0, 1 / 6)]))
    rng = random.Random(seed)
    h1 = h2 = 0
    for _ in range(n):
        m = sample(rng)
        h1 += level1(m, pairs, t1) < TOL1
        h2 += level2(m, t2) < TOL2
    lep = (ME, MMU, MTAU)
    return len(pairs), len(t1), len(t2), h1 / n, h2 / n, level1(lep, pairs, t1), level2(lep, t2)


if __name__ == "__main__":
    base = (0.25, 1 / 3, 0.5, 1.0, 2.0)
    n = 400000
    print("ensemble: three masses uniform in the logarithm, largest/smallest between 10 and 1e5;", n, "triples")
    print(f"tolerances: level 1 {TOL1:.0e}, level 2 {TOL2:.1e} (the lepton precision)")
    rows = (("base family, denominators <= 12", base, 12), ("half the exponents", (0.5, 1.0, 2.0), 12),
            ("twice the exponents", (1 / 6, 0.25, 1 / 3, 0.5, 2 / 3, 1.0, 1.5, 2.0, 3.0), 12),
            ("base family, denominators <= 8", base, 8), ("base family, denominators <= 16", base, 16))
    for name, expo, den in rows:
        nf, n1, n2, p1, p2, l1, l2 = run(expo, den, n)
        se1, se2 = math.sqrt(max(p1, 1 / n) / n), math.sqrt(max(p2, 1 / n) / n)
        print(f"{name:34s}: {nf:2d} formulas, {n1:3d} + {n2:3d} targets;  P1 = {p1:.2e} +- {se1:.0e},  P2 = {p2:.2e} +- {se2:.0e},"
              f"  joint = {p1 * p2:.1e};  leptons: {l1:.1e}, {l2:.1e}")
    # control: the quark triples (central PDG-type values in MeV; their uncertainties are percent-level, far above the tolerance)
    quarks = {"u,c,t": (2.16, 1273.0, 172570.0), "d,s,b": (4.70, 93.5, 4183.0)}
    pairs = [(p, q) for p in base for q in base if p > q]
    t1 = fractions_upto(12, 0.0, 1.0)
    for name, m in quarks.items():
        print(f"control {name}: nearest level-1 match {level1(m, pairs, t1):.1e} (mass uncertainties are ~1e-2: no test possible at 1e-5)")
