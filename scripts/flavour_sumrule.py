#!/usr/bin/env python3
"""Polyhedral flavour symmetries and the neutrino CP phase: predictions registered before the data.

If the neutrino mixing matrix has a fixed "solar" angle theta12^nu dictated by a discrete symmetry
and the charged-lepton correction is a 1-2 rotation, the Dirac phase obeys the sum rule
(S. T. Petcov, arXiv:1405.6006, eq. (30)):

    cos(delta) = tan(th23) / (sin(2 th12) sin(th13))
                 * [ cos(2 th12^nu) + (sin^2 th12 - cos^2 th12^nu) (1 - cot^2 th23 sin^2 th13) ].

Symmetry forms (sin^2 th12^nu):
    TBM  1/3            tetrahedron / cube (A4, S4)
    GRA  1/(2 + phi)    icosahedron (A5): tan th12^nu = 1/phi
    GRB  (3 - phi)/4    decagon / D10: cos th12^nu = phi/2, th12^nu = 36 deg
    HG   1/4            hexagon / D12: th12^nu = 30 deg
    BM   1/2            bimaximal (S4)

--selftest reproduces eqs. (31), (33)-(35) of the paper from its own inputs.
Inputs for the predictions: NuFIT 6.0 (arXiv:2410.05380), normal ordering, both data variants.
Errors are propagated by Monte Carlo with asymmetric Gaussians.  Standard library only.
"""
import math
import random
import sys

PHI = (1 + 5 ** 0.5) / 2
FORMS = {"TBM (tetrahedron/cube)": 1 / 3, "GRA (icosahedron)": 1 / (2 + PHI), "GRB (decagon)": (3 - PHI) / 4,
         "HG (hexagon)": 1 / 4, "BM (bimaximal)": 1 / 2}
# NuFIT 6.0, normal ordering: (best fit, +1 sigma, -1 sigma)
NUFIT = {
    "IC19, without SK atmospheric": {"s12": (0.307, 0.012, 0.011), "s23": (0.561, 0.012, 0.015),
                                     "s13": (0.02195, 0.00054, 0.00058), "delta": (177, 19, 20)},
    "IC24, with SK atmospheric": {"s12": (0.308, 0.012, 0.011), "s23": (0.470, 0.017, 0.013),
                                  "s13": (0.02215, 0.00056, 0.00058), "delta": (212, 26, 41)},
    # theta12 from the first JUNO result (arXiv:2511.14593, sin^2 th12 = 0.3092 +- 0.0087) combined
    # by inverse-variance weighting with the NuFIT 6.0 value; the other inputs as in the first set
    "IC19 + JUNO theta12": {"s12": (0.3084, 0.0069, 0.0069), "s23": (0.561, 0.012, 0.015),
                            "s13": (0.02195, 0.00054, 0.00058), "delta": (177, 19, 20)},
}


def cos_delta(s12, s23, s13, s12nu):
    t12, t13, t23 = (math.asin(math.sqrt(s)) for s in (s12, s13, s23))
    return (math.tan(t23) / (math.sin(2 * t12) * math.sin(t13))
            * ((1 - 2 * s12nu) + (s12 - (1 - s12nu)) * (1 - s13 / math.tan(t23) ** 2)))


# ---- residual symmetries G_e = Z_k, G_nu = Z_2 (Petcov, Titov, arXiv:2511.19408, eqs. (2)-(3), (6)-(7))
# B1: the second column is fixed, |U_e2|^2 = a;  B2: the first column is fixed, |U_e1|^2 = b.
# (name, type, sin^2 th12°, sin^2 th23° or sin^2 th13°)
RESIDUAL = [("B1  = TM2, cube (1,1,1)-(1,0,0)", "B1", 1 / 3, 1 / 2),
            ("B1A5, icosahedron (0,1,phi)-(0,1,0)", "B1", 1 / (2 + PHI), 1 / 2),
            ("B2S4 = TM1, cube (1,1,1)-(0,1,1)", "B2", 1 / 6, 1 / 5)]


def residual(kind, s12o, other, s13, s23):
    """Returns (sin^2 th12, cos delta) for measured sin^2 th13, sin^2 th23."""
    c13, c23 = 1 - s13, 1 - s23
    root = 2 * math.sqrt(s23 * c23 * s13)
    if kind == "B1":
        num = c13 * ((1 - s12o) * (1 - other) - c23) + s12o * (c23 - s13 * s23)
        return s12o / c13, -num / (root * math.sqrt(s12o * (c13 - s12o)))
    b = (1 - s12o) * (1 - other)
    num = c13 * (s12o - c23) + b * (c23 - s13 * s23)
    return 1 - b / c13, num / (root * math.sqrt(b * (c13 - b)))


def selftest_residual():
    # Table 2 of arXiv:2511.19408, normal ordering (NuFIT 6.0 with SK: sin^2 th13 = 0.02215, sin^2 th23 = 0.470)
    want = [(0.341, 0.278), (0.283, 0.319), (0.318, -0.131)]
    ok = True
    for (name, kind, s12o, other), (w12, wcd) in zip(RESIDUAL, want):
        g12, gcd = residual(kind, s12o, other, 0.02215, 0.470)
        good = abs(g12 - w12) < 0.001 and abs(gcd - wcd) < 0.001
        ok &= good
        print(f"   {name:38s} paper {w12:.3f}, {wcd:+.3f}   here {g12:.3f}, {gcd:+.3f}   {'ok' if good else 'MISMATCH'}")
    return ok


def draw(rng, x):
    best, up, down = x
    z = rng.gauss(0, 1)
    return best + z * (up if z > 0 else down)


def selftest():
    # inputs: eqs. (3)-(5) of arXiv:1405.6006 (normal ordering); expected: eqs. (31), (33)-(35)
    expected = {"TBM (tetrahedron/cube)": -0.0851, "GRA (icosahedron)": 0.273, "GRB (decagon)": -0.161,
                "HG (hexagon)": 0.438}
    ok = True
    for name, want in expected.items():
        got = cos_delta(0.308, 0.425, 0.0234, FORMS[name])
        good = abs(got - want) < 0.002
        ok &= good
        print(f"   {name:24s} paper {want:+.4f}   here {got:+.4f}   {'ok' if good else 'MISMATCH'}")
    return ok


def main():
    print("self-test against arXiv:1405.6006:")
    if not selftest():
        sys.exit(1)
    print("self-test against arXiv:2511.19408 (sin^2 theta12, cos delta):")
    if not selftest_residual():
        sys.exit(1)
    if "--selftest" in sys.argv:
        return
    rng = random.Random(7)
    print("\nsin^2 theta12 of each form before the charged-lepton correction, against the measurement")
    print("   (NuFIT 6.0: 0.307 +0.012 -0.011;  with JUNO: 0.3084 +- 0.0069):")
    for name, s in FORMS.items():
        sig = (s - 0.307) / (0.012 if s > 0.307 else 0.011)
        sigj = (s - 0.3084) / 0.0069
        print(f"   {name:24s} {s:.4f}  ({math.degrees(math.asin(math.sqrt(s))):.2f} deg)  {sig:+.1f} sigma;  with JUNO {sigj:+.1f} sigma")
    for label, d in NUFIT.items():
        print(f"\nNuFIT 6.0, normal ordering, {label}:")
        dm = d["delta"]
        print(f"   measured delta = {dm[0]} (+{dm[1]} -{dm[2]}) deg  ->  cos(delta) = {math.cos(math.radians(dm[0])):+.2f}")
        for name, s12nu in FORMS.items():
            best = cos_delta(d["s12"][0], d["s23"][0], d["s13"][0], s12nu)
            mc = sorted(cos_delta(draw(rng, d["s12"]), draw(rng, d["s23"]), draw(rng, d["s13"]), s12nu)
                        for _ in range(20000))
            lo, hi = mc[int(0.16 * len(mc))], mc[int(0.84 * len(mc))]
            physical = sum(abs(c) <= 1 for c in mc) / len(mc)
            if abs(best) <= 1:
                a = math.degrees(math.acos(best))
                angles = f"delta = {a:.0f} or {360 - a:.0f} deg"
            else:
                angles = "no solution"
            print(f"   {name:24s} cos(delta) = {best:+.3f}  (68 %: {lo:+.2f} .. {hi:+.2f});  {angles};"
                  f"  allowed in {100 * physical:.0f} % of draws")

    print("\n=== residual symmetries: both sin^2 theta12 and cos(delta) are predicted ===")
    print("measured sin^2 theta12 with JUNO: 0.3084 +- 0.0069")
    for label in ("IC19, without SK atmospheric", "IC24, with SK atmospheric"):
        d = NUFIT[label]
        dm = d["delta"]
        print(f"\nNuFIT 6.0, normal ordering, {label}  (sin^2 th23 = {d['s23'][0]}, measured cos delta = "
              f"{math.cos(math.radians(dm[0])):+.2f}):")
        for name, kind, s12o, other in RESIDUAL:
            b12, bcd = residual(kind, s12o, other, d["s13"][0], d["s23"][0])
            mc = sorted(residual(kind, s12o, other, draw(rng, d["s13"]), draw(rng, d["s23"]))[1] for _ in range(20000))
            lo, hi = mc[int(0.16 * len(mc))], mc[int(0.84 * len(mc))]
            print(f"   {name:38s} sin^2 th12 = {b12:.4f} ({(b12 - 0.3084) / 0.0069:+.1f} sigma);"
                  f"  cos(delta) = {bcd:+.3f}  (68 %: {lo:+.2f} .. {hi:+.2f})")


if __name__ == "__main__":
    main()
