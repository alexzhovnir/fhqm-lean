#!/usr/bin/env python3
"""The S4 model of R. Krishnan (arXiv:1912.02451) with sin(theta13) = sin(pi/12)/sqrt(3).

Reproduces the structure of the paper, compares its predictions with current data and
recomputes its neutrino masses (the masses quoted in the paper do not reproduce the solar
splitting it uses as input; see section 3).
Standard library only.  Lean counterpart: FHQM/FlavourEdgeAngle.lean.

Structure of the model (cube basis):
  * charged leptons are the three states of the 120-degree rotation (diagonalised by U_omega);
  * the heavy-neutrino mass matrix is  M = s*1 + f*Theta(alpha),  Theta built from the triplet
        phi = (sin(alpha)/sqrt2, -2 cos(alpha), -sin(alpha)/sqrt2);
    it is invariant under the 180-degree rotation about the edge axis (1,0,1) for EVERY alpha;
  * eigenvalues of Theta: -2cos(alpha), cos(alpha)-1, cos(alpha)+1; eigenvectors rotated by
    alpha/2 away from the tribimaximal ones, so |U_e3|^2 = sin^2(alpha/2)/3;
  * the paper takes alpha = -pi/6 (tuned, then encoded in an auxiliary group of order 995328).
"""
import math

R2, R3, R6 = math.sqrt(2), math.sqrt(3), math.sqrt(6)

# NuFIT 6.0, normal ordering (same numbers as scripts/neutrino_prediction.py, flavour_sumrule.py)
DM21, D_DM21 = 7.49e-5, 0.19e-5
DM31 = {"with SK atm": (2.513e-3, 0.020e-3), "without SK atm": (2.534e-3, 0.024e-3)}
S13 = {"with SK atm": (0.02215, 0.00057), "without SK atm": (0.02195, 0.00056)}
S12_JUNO = (0.3084, 0.0069)
S23 = {"with SK atm": (0.470, 0.017, 0.013), "without SK atm": (0.561, 0.012, 0.015)}
DELTA = {"with SK atm": (212.0, 26.0, 41.0), "without SK atm": (177.0, 19.0, 20.0)}
# cosmological limits on the sum of masses, 95 % CL, as quoted in the abstracts (not re-derived)
SUM_LIMITS = {"DESI DR2 BAO + CMB, LambdaCDM (arXiv:2503.14744)": 64.2,
              "same, Feldman-Cousins": 53.0,
              "DESI DR2 + ACT likelihood (arXiv:2504.18464)": 77.0,
              "DESI DR2 results IV, LambdaCDM (arXiv:2607.27410)": 59.2,
              "same, w0waCDM": 166.0}


def theta_matrix(alpha):
    f1, f2, f3 = math.sin(alpha) / R2, -2 * math.cos(alpha), -math.sin(alpha) / R2
    return [[0, f3, f2], [f3, 0, f1], [f2, f1, 0]]


def matvec(m, v):
    return [sum(m[i][j] * v[j] for j in range(3)) for i in range(3)]


def check_structure():
    print("1. Structure: invariant under the edge rotation and diagonalised for every alpha")
    p = [[0, 0, 1], [0, -1, 0], [1, 0, 0]]
    worst = 0.0
    for alpha in (-math.pi / 6, 0.3, 1.1, -2.0):
        th = theta_matrix(alpha)
        # invariance: P Theta P = Theta
        pt = [[sum(p[i][k] * th[k][l] * p[l][j] for k in range(3) for l in range(3)) for j in range(3)]
              for i in range(3)]
        worst = max(worst, max(abs(pt[i][j] - th[i][j]) for i in range(3) for j in range(3)))
        h = alpha / 2
        vecs = [([1 / R2, 0, 1 / R2], -2 * math.cos(alpha)),
                ([math.sin(h) / R2, math.cos(h), -math.sin(h) / R2], math.cos(alpha) - 1),
                ([-math.cos(h) / R2, math.sin(h), math.cos(h) / R2], math.cos(alpha) + 1)]
        for v, lam in vecs:
            w = matvec(th, v)
            worst = max(worst, max(abs(w[i] - lam * v[i]) for i in range(3)))
        ue = [sum(v) ** 2 / 3 for v, _ in vecs]          # weights on the electron (1,1,1)/sqrt3
        worst = max(worst, abs(ue[0] - 2 / 3), abs(ue[1] - math.cos(h) ** 2 / 3),
                    abs(ue[2] - math.sin(h) ** 2 / 3))
    print(f"   largest deviation over four values of alpha: {worst:.1e}")
    print("   -> the symmetry of the cube fixes |U_e1|^2 = 2/3 and leaves the angle free:")
    print("      |U_e3|^2 = sin^2(alpha/2)/3 takes every value between 0 and 1/3")
    kap = 23 / 4
    print(f"   potential of the paper: sin(alpha) = sqrt(8 - k)/3, cos(alpha) = sqrt(1 + k)/3;")
    print(f"   alpha = pi/6 needs k = 23/4: sqrt(8-k)/3 = {math.sqrt(8 - kap) / 3:.4f},"
          f" sqrt(1+k)/3 = {math.sqrt(1 + kap) / 3:.4f} (= 1/2, sqrt3/2)")


def mixing():
    print("\n2. Mixing for alpha = -pi/6 (theta = -pi/12, zeta = pi/2)")
    th, zeta = -math.pi / 12, math.pi / 2
    s13 = math.sin(th) ** 2 / 3
    s12 = 1 - 2 / (3 - math.sin(th) ** 2)
    s23 = 0.5 * (1 + R6 * math.sin(2 * th) * math.cos(zeta) / (3 - math.sin(th) ** 2))
    jar = math.sin(2 * th) * math.sin(zeta) / (6 * R6)
    print(f"   sin^2 theta13 = {s13:.6f}  ( (2-sqrt3)/12 = {(2 - R3) / 12:.6f} )")
    print(f"   sin^2 theta12 = {s12:.6f}  ( (2+sqrt3)/(10+sqrt3) = {(2 + R3) / (10 + R3):.6f} )")
    print(f"   sin^2 theta23 = {s23:.6f},  J = {jar:.6f} ( -1/(12 sqrt6) = {-1 / (12 * R6):.6f} ),"
          "  delta = -90 deg")
    print("   comparison with NuFIT 6.0 (normal ordering) and JUNO:")
    for name in S13:
        v, e = S13[name]
        print(f"      theta13, {name}: {v} +- {e}  -> prediction is {(s13 - v) / e:+.2f} sigma away")
    v, e = S12_JUNO
    print(f"      theta12 (NuFIT + JUNO): {v} +- {e}  -> {(s12 - v) / e:+.2f} sigma")
    for name in S23:
        v, up, dn = S23[name]
        e = up if 0.5 > v else dn
        print(f"      theta23, {name}: {v} +{up} -{dn}  -> 1/2 is {(0.5 - v) / e:+.1f} sigma"
              " (one-sided error; the profile is not Gaussian)")
    for name in DELTA:
        v, up, dn = DELTA[name]
        e = up if 270 > v else dn
        print(f"      delta, {name}: {v} +{up} -{dn} deg  -> 270 deg is {(270 - v) / e:+.1f} sigma")


LAM = (-R3, R3 / 2 - 1, R3 / 2 + 1)        # eigenvalues of Theta(pi/6), see FlavourEdgeAngle.lean


def masses_from(r, m):
    """Light masses m_i = m/|lam_i + r| (formulas (102)-(104) of the paper)."""
    return [m / abs(l + r) for l in LAM]


def solutions(dm21, dm31):
    """All (r, m) with normal ordering that reproduce the two mass splittings."""
    target = dm21 / dm31

    def f(r):
        inv = [1 / (l + r) ** 2 for l in LAM]
        return (inv[1] - inv[0]) / (inv[2] - inv[0]) - target

    out, n, lo, hi = [], 400000, -8.0, 8.0
    prev_r, prev_f = None, None
    for i in range(n + 1):
        r = lo + (hi - lo) * i / n
        if min(abs(l + r) for l in LAM) < 1e-6:
            prev_r, prev_f = None, None
            continue
        v = f(r)
        if prev_f is not None and prev_f * v < 0 and abs(prev_f) < 1 and abs(v) < 1:
            a, b = prev_r, r
            for _ in range(80):
                mid = (a + b) / 2
                if f(a) * f(mid) <= 0:
                    b = mid
                else:
                    a = mid
            root = (a + b) / 2
            inv = [1 / (l + root) ** 2 for l in LAM]
            if inv[0] < inv[1] < inv[2]:                       # m1 < m2 < m3
                m = math.sqrt(dm31 / (inv[2] - inv[0]))
                out.append((root, m, masses_from(root, m)))
        prev_r, prev_f = r, v
    return out


def mbb(ms, sign3=1):
    return abs(2 / 3 * ms[0] + (2 + R3) / 12 * ms[1] + sign3 * (2 - R3) / 12 * ms[2])


def neutrino_masses():
    print("\n3. Light neutrino masses (two parameters r, m for three masses)")
    print("   a) the numbers quoted in the paper: r = -2.32 ... -2.27, m = 20.5 ... 22.7 meV,")
    print("      m1 = 5.1-5.6, m2 = 8.5-9.3, m3 = 49.4-51.3 meV, sum = 63.1-66.1 meV")
    corners = [masses_from(r, m) for r in (-2.32, -2.27) for m in (20.5, 22.7)]
    rng = [(min(c[i] for c in corners), max(c[i] for c in corners)) for i in range(3)]
    d21 = [c[1] ** 2 - c[0] ** 2 for c in corners]
    d31 = [c[2] ** 2 - c[0] ** 2 for c in corners]
    print("      from the quoted masses alone: m2^2 - m1^2 <= 9.3^2 - 5.1^2 = "
          f"{9.3 ** 2 - 5.1 ** 2:.1f} meV^2, below the paper's own input 67.9-80.1 meV^2;")
    print(f"      with its (r, m): m1 = {rng[0][0]:.1f}-{rng[0][1]:.1f}, m2 = {rng[1][0]:.1f}-"
          f"{rng[1][1]:.1f} meV (as quoted), dm21 = {min(d21):.0f}-{max(d21):.0f} meV^2,"
          f" dm31 = {min(d31):.0f}-{max(d31):.0f} meV^2")
    print("      -> the masses quoted in the paper do not reproduce the solar splitting it uses.")
    print("   b) all solutions of the model's formulas for NuFIT 6.0 (normal ordering):")
    for name, (dm31, d31e) in DM31.items():
        for r, m, ms in solutions(DM21, dm31):
            var = 0.0
            for a, b in ((DM21 + D_DM21, dm31), (DM21, dm31 + d31e)):
                alt = min(solutions(a, b), key=lambda q: abs(q[0] - r))
                var += (sum(alt[2]) - sum(ms)) ** 2
            same_sign = all(l + r < 0 for l in LAM) or all(l + r > 0 for l in LAM)
            mb = (f"m_bb = {mbb(ms) * 1e3:.2f} meV" if same_sign else
                  f"m_bb = {mbb(ms, -1) * 1e3:.2f} or {mbb(ms) * 1e3:.2f} meV (relative sign of m3)")
            print(f"      {name}: r = {r:+.4f}, m = {m * 1e3:.2f} meV;  m1, m2, m3 = "
                  + ", ".join(f"{x * 1e3:.2f}" for x in ms)
                  + f" meV;  sum = {sum(ms) * 1e3:.2f} +- {math.sqrt(var) * 1e3:.2f} meV;  {mb}")
    r, m, ms = solutions(DM21, DM31["with SK atm"][0])[0]
    rule = sum(c * (l + r) / m for c, l in zip((LAM[1] - LAM[2], LAM[2] - LAM[0], LAM[0] - LAM[1]),
                                               LAM))
    print("   mass sum rule  -2/m1 + (1 + 3 sqrt3/2)/m2 + (1 - 3 sqrt3/2)/m3 = 0 for inverse masses"
          f" (lam_i + r)/m: residual {rule * m:.1e}")
    floor = (math.sqrt(DM21) + math.sqrt(DM31["with SK atm"][0])) * 1e3
    print(f"   smallest possible sum for normal ordering (m1 = 0): {floor:.1f} meV")
    print("   cosmological upper limits on the sum (95 % CL, quoted from abstracts):")
    sums = sorted(sum(q[2]) * 1e3 for q in solutions(DM21, DM31["with SK atm"][0]))
    for name, lim in SUM_LIMITS.items():
        verdict = ", ".join(f"{v:.1f} " + ("above" if v > lim else "below") for v in sums)
        print(f"      {lim:6.1f} meV  {name}:  predictions {verdict}")


def where_pi12():
    print("\n4. Two occurrences of pi/12")
    print("   mixing (this model):  theta = alpha/2 with alpha = pi/6 chosen; in the auxiliary group")
    print("      the entries of the triplet come out as  cos(pi/4)/2 = "
          f"{math.cos(math.pi / 4) / 2:.4f}  and  2 sin(2pi/3) = {2 * math.sin(2 * math.pi / 3):.4f}")
    print("      (eighth roots of unity against cube roots of unity: C24 = C8 x C3)")
    print("   masses (Koide circle): the electron is massless at  3pi/4 - 2pi/3 = pi/12 ="
          f" {3 * math.pi / 4 - 2 * math.pi / 3:.6f}")
    print("      (3pi/4 from sqrt2 = 1/cos(pi/4), 2pi/3 from three generations)")
    print("   same arithmetic (45 degrees against 120 degrees); in the model the 45-degree phases")
    print("   are put in by hand, and the charged-lepton masses are three free couplings.")


def main():
    check_structure()
    mixing()
    neutrino_masses()
    where_pi12()


if __name__ == "__main__":
    main()
