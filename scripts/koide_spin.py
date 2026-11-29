#!/usr/bin/env python3
"""Three axes of the cube for spin 1/2: Koide's sqrt2 and the angle pi/12; tests of two
"borderline" formulas built on the same numbers.

1. The observation of C. Brannen (arXiv:1006.3114, Found. Phys. 40 (2010) 1681) in the form
   proved in FHQM/KoideSpin.lean: the matrix of overlaps (Gram matrix) of the three states
   "spin up along x, y, z" is a Hermitian circulant with |b|^2 = a^2/2 and phase pi/12.
2. The charged leptons in the same language.
3. The massless point and the angle of 15 degrees (Harari-Haut-Weyers 1978).
4. Tests against current data (inputs read from the sources, see the constants):
   a) Brannen's neutrino angle 2/9 + pi/12 with the first JUNO result;
   b) A. Rivero's quark triple (arXiv:1111.7232): strange, charm, bottom from the lepton
      parameters multiplied by three, and the top quark from the chain.
   The quark angles of P. Zenczykowski (arXiv:1210.4125) are tested in scripts/quark_angles.py.

Standard library only.
"""
import cmath
import math

R2, R3 = math.sqrt(2), math.sqrt(3)
M_E, M_MU, M_TAU, M_TAU_ERR = 0.51099895, 105.6583755, 1776.93, 0.09          # PDG 2024, MeV
# PDG 2024 quark masses (MS-bar: u, d, s at 2 GeV; c, b at their own mass; t direct), MeV
PDG_Q = {"s": (93.5, 0.8), "c": (1273.0, 4.6), "b": (4183.0, 7.0), "t": (172570.0, 290.0)}
# Running masses at the common scale M_Z, full SM (Huang & Zhou, arXiv:2009.04851, Table 2), MeV
MZ_Q = {"s": (53.16, 4.61), "c": (620.0, 17.0), "b": (2839.0, 26.0), "t": (168260.0, 750.0)}
# NuFIT 6.0, normal ordering (arXiv:2410.05380, Table 1); JUNO, first 59 days (arXiv:2511.14593);
# JUNO, 207 days (arXiv:2609.37895, abstract: dm31 = +2.509 +0.027 -0.025, dm21 = 7.388 +- 0.078), eV^2
NU = {"NuFIT 6.0 with SK atm": (7.49e-5, 0.19e-5, 2.513e-3, 0.020e-3),
      "NuFIT 6.0 without SK atm": (7.49e-5, 0.19e-5, 2.534e-3, 0.024e-3),
      "JUNO dm21 + NuFIT dm31 (with SK)": (7.50e-5, 0.12e-5, 2.513e-3, 0.020e-3),
      "JUNO 207 days, both splittings": (7.388e-5, 0.078e-5, 2.509e-3, 0.026e-3)}
TM1_ANGLE = (14.869, 0.194)        # degrees, from sin^2 theta13 (scripts/koide_hexagon.py, item 9)
SIN_CABIBBO = (0.2243, 0.0008)     # |V_us|, PDG 2024


def mat(a, b, c, d):
    return [[a, b], [c, d]]


def mul(x, y):
    return [[sum(x[i][k] * y[k][j] for k in range(2)) for j in range(2)] for i in range(2)]


def trace(x):
    return x[0][0] + x[1][1]


def proj(n):
    """(1 + n.sigma)/2."""
    return mat((1 + n[2]) / 2, (n[0] - 1j * n[1]) / 2, (n[0] + 1j * n[1]) / 2, (1 - n[2]) / 2)


def brannen_roots(delta):
    return [1 + R2 * math.cos(delta + 2 * math.pi * k / 3) for k in range(3)]


def koide_q(x):
    return sum(v * v for v in x) / sum(x) ** 2


def section_axes():
    print("1. Three states of a spin 1/2 along the axes of the cube")
    x, y, z = proj((1, 0, 0)), proj((0, 1, 0)), proj((0, 0, 1))
    print("   transition probabilities tr(P_i P_j):",
          ", ".join(f"{trace(mul(a, b)).real:.3f}" for a, b in ((x, y), (y, z), (z, x))),
          "  (perpendicular axes: mutually unbiased)")
    loop = trace(mul(mul(x, y), z))
    print(f"   loop tr(P_x P_y P_z) = {loop.real:.4f}{loop.imag:+.4f}i = (1+i)/4:"
          f" modulus {abs(loop):.6f} = (1/sqrt2)^3, phase {cmath.phase(loop) / math.pi:.4f} pi")
    print("   eight octants (signs of the three axes) and the phase of the loop:")
    plus, minus = [], []
    for s1 in (1, -1):
        for s2 in (1, -1):
            for s3 in (1, -1):
                t = trace(mul(mul(proj((s1, 0, 0)), proj((0, s2, 0))), proj((0, 0, s3))))
                (plus if t.imag > 0 else minus).append((s1, s2, s3))
    print(f"      phase +pi/4: {plus}")
    print(f"      phase -pi/4: {minus}")
    print("      (the two tetrahedra of the star tetrahedron: product of the signs = +1 / -1)")
    eta = cmath.exp(1j * math.pi / 12) / R2
    print(f"   symmetric choice of phases: every overlap is eta = e^(i pi/12)/sqrt2 ="
          f" {eta.real:.5f}{eta.imag:+.5f}i;  eta^3 = {(eta ** 3).real:.4f}{(eta ** 3).imag:+.4f}i")
    eig = sorted(1 + 2 * (eta * cmath.exp(2j * math.pi * k / 3)).real for k in range(3))
    print("   eigenvalues of the matrix of overlaps circ(1, eta, conj eta):",
          ", ".join(f"{v:.6f}" for v in eig))
    print(f"      = 0, (3 - sqrt3)/2 = {(3 - R3) / 2:.6f}, (3 + sqrt3)/2 = {(3 + R3) / 2:.6f};"
          f"  Koide ratio of the three: {koide_q(eig):.12f}")
    print("      the zero is forced: three vectors in a two-dimensional space are dependent")
    print(f"      ratio of the non-zero ones: {eig[1] / eig[2]:.6f} = 2 - sqrt3 = tan(15 deg) ="
          f" {math.tan(math.pi / 12):.6f}")


def lepton_numbers(m_tau):
    x = [math.sqrt(v) for v in (M_E, M_MU, m_tau)]
    mean = sum(x) / 3
    amp2 = sum((v / mean - 1) ** 2 for v in x) / 3 / 2          # |b|^2 in units a = 1
    delta = math.acos((x[2] / mean - 1) / (2 * math.sqrt(amp2)))
    return x, mean, amp2, delta


def section_leptons():
    print("\n2. The charged leptons in the same language (matrix with eigenvalues sqrt(m))")
    x, mean, amp2, delta = lepton_numbers(M_TAU)
    up = lepton_numbers(M_TAU + M_TAU_ERR)
    p = [v / sum(x) for v in x]
    print(f"   mean transition probability |b|^2/a^2 = {amp2:.6f} +- {abs(up[2] - amp2):.6f}"
          "   (1/2 for perpendicular axes; this is the Koide relation)")
    print(f"   link phase delta = {delta:.6f} +- {abs(up[3] - delta):.6f}"
          f"   (2/9 = {2 / 9:.6f};  spin 1/2: pi/12 = {math.pi / 12:.6f})")
    print(f"   flux through the triangle Phi = 3 delta = {3 * delta:.5f}"
          f"   (spin 1/2: pi/4 = {math.pi / 4:.5f}; difference {math.pi / 4 - 3 * delta:.5f} rad ="
          f" {math.degrees(math.pi / 4 - 3 * delta):.2f} deg)")
    det = x[0] * x[1] * x[2] / mean ** 3
    print(f"   determinant (a = 1): {det:.5f} = cos(Phi)/sqrt2 - 1/2 ="
          f" {math.cos(3 * delta) / R2 - 0.5:.5f}   (0 for a spin 1/2: massless electron)")
    print("   weights sqrt(m)/sum on the three generation states:",
          ", ".join(f"{v:.5f}" for v in p))
    print(f"      for a spin 1/2:  0, {(1 - 1 / R3) / 2:.5f}, {(1 + 1 / R3) / 2:.5f}"
          "   (= sin^2, cos^2 of half the angle between a face axis and the body diagonal)")
    print("      -> the electron is the 1.3 % by which the three states fail to fit into two"
          " dimensions")
    # control: the same construction for a spin 1 (coherent state seen from the three-fold axis)
    c2 = (-1 + 2 * R2) / 3
    c = math.sqrt(c2)
    w = [((1 - c) / 2) ** 2, (1 - c2) / 2, ((1 + c) / 2) ** 2]
    d1 = math.acos((3 * w[2] - 1) / R2)
    print(f"   control (not a fit): a spin 1 instead of 1/2 with the Koide condition gives weights"
          f" {w[0]:.5f}, {w[1]:.5f}, {w[2]:.5f}, delta = {d1:.5f}")
    print(f"      -> {(d1 - delta) / abs(up[3] - delta):+.0f} sigma from the measured angle:"
          " no simple spin reproduces 2/9")


def section_fifteen():
    print("\n3. The massless point and the angle of 15 degrees")
    print(f"   at the massless point sqrt(m2/m3) = tan 15 deg = 2 - sqrt3 = {2 - R3:.6f},"
          f"  m2/m3 = (2 - sqrt3)/(2 + sqrt3) = {(2 - R3) / (2 + R3):.6f}")
    print("   (Harari, Haut, Weyers 1978: a massless lightest quark, this mass ratio and a mixing"
          " angle of 15 deg)")
    rows = [("15 deg (massless point; TM1 pattern of Zhou and Krishnan)", 15.0, None),
            ("TM1 rotation angle from sin^2 theta13", TM1_ANGLE[0], TM1_ANGLE[1]),
            ("arctan sqrt(m_mu/m_tau)", math.degrees(math.atan(math.sqrt(M_MU / M_TAU))), None),
            ("Cabibbo angle, arcsin |V_us|", math.degrees(math.asin(SIN_CABIBBO[0])),
             math.degrees(SIN_CABIBBO[1] / math.sqrt(1 - SIN_CABIBBO[0] ** 2))),
            ("Koide angle of the charged leptons, 2/9 rad", math.degrees(2 / 9), None)]
    for name, val, err in rows:
        tail = f" +- {err:.2f}" if err else ""
        print(f"      {val:7.3f}{tail:9s} deg   {name}")
    print("   -> a cluster between 12.7 and 15 degrees; only the TM1 angle is compatible with 15.")


def section_neutrino():
    print("\n4a. Brannen's neutrino formula: the same circle with the angle 2/9 + pi/12")
    delta = 2 / 9 + math.pi / 12
    m = sorted(v * v for v in brannen_roots(delta))

    def ratio(d):
        q = sorted(v * v for v in brannen_roots(d))
        return (q[1] ** 2 - q[0] ** 2) / (q[2] ** 2 - q[0] ** 2)

    pred = ratio(delta)
    print(f"   predicted dm21/dm31 = {pred:.5f} (no free parameter)")
    for name, (d21, e21, d31, e31) in NU.items():
        meas = d21 / d31
        err = meas * math.hypot(e21 / d21, e31 / d31)
        lo, hi = math.pi / 12 + 1e-9, math.pi / 3
        for _ in range(200):
            mid = (lo + hi) / 2
            if (ratio(lo) - meas) * (ratio(mid) - meas) <= 0:
                hi = mid
            else:
                lo = mid
        fit = (lo + hi) / 2
        slope = (ratio(fit + 1e-6) - ratio(fit - 1e-6)) / 2e-6
        scale = math.sqrt(d31 / (m[2] ** 2 - m[0] ** 2))
        print(f"   {name}: measured {meas:.5f} +- {err:.5f} -> {(pred - meas) / err:+.2f} sigma;"
              f" angle that fits: {fit:.4f} +- {err / abs(slope):.4f} (predicted {delta:.4f})")
        if name.startswith("JUNO"):
            window = 2 * abs(delta - fit) / (math.pi / 3 - math.pi / 12)
            print(f"      masses: {', '.join(f'{scale * v * 1e3:.2f}' for v in m)} meV,"
                  f" sum {scale * sum(m) * 1e3:.1f} meV")
            print(f"      chance for one guessed angle in [pi/12, pi/3] to come this close:"
                  f" {100 * window:.1f} %")
    now = NU["JUNO 207 days, both splittings"]
    meas = now[0] / now[2]
    err = meas * math.hypot(now[1] / now[0], now[3] / now[2])
    print(f"   -> with the 207-day JUNO result the prediction is {100 * (pred / meas - 1):.1f} % above the measurement:"
          f" {(pred - meas) / err:+.1f} sigma")
    print("      (errors of the two splittings combined as independent; their correlation is not given in the abstract).")
    print("      Brannen's neutrino angle is disfavoured, not yet excluded; more JUNO data will decide.")


def third_up(m1, m2):
    """The heavier solution of the Koide relation for a third mass."""
    s = math.sqrt(m1) + math.sqrt(m2)
    return (s * (2 + math.sqrt(3 + 6 * math.sqrt(m1 * m2) / s ** 2))) ** 2


def section_rivero():
    print("\n4b. Rivero's quark triple: lepton scale and lepton angle multiplied by three")
    x, mean, amp2, delta = lepton_numbers(M_TAU)
    scale = mean ** 2                                       # M with sqrt(m) = sqrt(M) (1 + ...)
    roots = brannen_roots(3 * delta)
    pred = sorted((3 * scale * v * v, v) for v in roots)
    names = ("s", "c", "b")
    print(f"   lepton scale M = {scale:.2f} MeV, angle {delta:.5f};  quark triple: M_q = 3M,"
          f" angle 3 delta = {3 * delta:.5f}  (the root of the lightest is negative)")
    vals = {}
    for (mass, _), name in zip(pred, names):
        vals[name] = mass
        ref, err = PDG_Q[name]
        print(f"      m_{name} = {mass:8.1f} MeV   PDG 2024: {ref} +- {err}"
              f"   -> {(mass - ref) / err:+.1f} sigma ({100 * (mass / ref - 1):+.1f} %)")
    top = third_up(vals["c"], vals["b"])
    ref, err = PDG_Q["t"]
    print(f"      m_t = {top / 1e3:8.2f} GeV   from the Koide relation for (c, b, t);"
          f" PDG 2024: {ref / 1e3} +- {err / 1e3}   -> {(top - ref) / err:+.1f} sigma")
    print("   the PDG numbers above are defined at three different scales; at one common scale"
          " (M_Z):")
    for a, b in (("s", "b"), ("c", "b"), ("b", "t")):
        pr = (vals[a] / vals[b]) if b != "t" else vals["b"] / top
        mz = MZ_Q[a][0] / MZ_Q[b][0]
        mz_err = mz * math.hypot(MZ_Q[a][1] / MZ_Q[a][0], MZ_Q[b][1] / MZ_Q[b][0])
        print(f"      m_{a}/m_{b}: predicted {pr:.5f},  at M_Z {mz:.5f} +- {mz_err:.5f}"
              f"   -> {(pr - mz) / mz_err:+.1f} sigma ({100 * (pr / mz - 1):+.0f} %)")

    def q_signed(ms):
        return sum(ms) / (-math.sqrt(ms[0]) + math.sqrt(ms[1]) + math.sqrt(ms[2])) ** 2

    print(f"   Koide ratio of (-sqrt s, sqrt c, sqrt b): {q_signed([PDG_Q[k][0] for k in names]):.4f}"
          f" with the PDG numbers, {q_signed([MZ_Q[k][0] for k in names]):.4f} at M_Z  (2/3 = 0.6667)")
    print("   -> two of three masses within 2 sigma and the top within 0.4 %, but only for masses")
    print("      taken at different scales; the charm quark misses by 7 %, and at a common scale")
    print("      the ratios are off by 17-48 %. Not confirmed.")


def main():
    section_axes()
    section_leptons()
    section_fifteen()
    section_neutrino()
    section_rivero()


if __name__ == "__main__":
    main()
