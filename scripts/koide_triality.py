#!/usr/bin/env python3
"""Koide parametrization as a matrix that commutes with the three-fold rotation of the cube.

Numbers for FHQM/KoideTriality.lean and FHQM/KoidePotential.lean.  Standard library only.

X = a*1 + s*(P + P^2) + t*i*(P - P^2),  P = cyclic permutation of the three axes.
Eigenvalues (square roots of the masses):
    charge 1   (state on the axis (1,1,1)):  a + 2s
    charge w   :                             a - s - sqrt(3) t
    charge w^2 :                             a - s + sqrt(3) t
Koide's relation  <=>  a^2 = 2 (s^2 + t^2).

Masses: PDG 2024 (MeV); only the tau mass has a relevant uncertainty.
"""
import math

M_E = 0.51099895
M_MU = 105.6583755
M_TAU, M_TAU_ERR = 1776.93, 0.09


def decompose(m_axis, m_lo, m_hi):
    """Return (a, s, t) with m_axis on the axis state and m_lo < m_hi on the charged states."""
    xa, xl, xh = math.sqrt(m_axis), math.sqrt(m_lo), math.sqrt(m_hi)
    a = (xa + xl + xh) / 3
    s = (xa - a) / 2
    t = (xh - xl) / (2 * math.sqrt(3))
    return a, s, t


def spectrum(a, s, t):
    r3 = math.sqrt(3)
    return a + 2 * s, a - s - r3 * t, a - s + r3 * t


def report(mtau):
    a, s, t = decompose(M_E, M_MU, mtau)
    koide = 2 * (s * s + t * t) / (a * a)
    delta = math.atan2(t, s)
    return a, s, t, koide, delta


def main():
    a, s, t, koide, delta = report(M_TAU)
    _, _, _, k_lo, d_lo = report(M_TAU - M_TAU_ERR)
    _, _, _, k_hi, d_hi = report(M_TAU + M_TAU_ERR)
    k_err = abs(k_hi - k_lo) / 2
    d_err = abs(d_hi - d_lo) / 2

    print("Electron on the axis (charge 1), muon and tau on the charged states")
    print(f"  a = {a:.5f}   s = {s:.5f}   t = {t:.5f}   (MeV^1/2)")
    x = spectrum(a, s, t)
    print("  check of the spectrum: sqrt(m) =", ", ".join(f"{v:.5f}" for v in x),
          " vs ", ", ".join(f"{math.sqrt(m):.5f}" for m in (M_E, M_MU, M_TAU)))
    assert all(abs(v - math.sqrt(m)) < 1e-9 for v, m in zip(x, (M_E, M_MU, M_TAU)))

    print()
    print("Koide condition a^2 = 2(s^2+t^2):")
    print(f"  2(s^2+t^2)/a^2 = {koide:.6f} +- {k_err:.6f}   (exact Koide: 1)")
    print(f"  deviation = {(koide - 1) / k_err:+.2f} sigma (uncertainty from m_tau only)")

    print()
    print("Weights of the three parts of X in tr X^2 = 3a^2 + 6s^2 + 6t^2:")
    tot = 3 * a * a + 6 * s * s + 6 * t * t
    print(f"  multiple of the identity (a):                 {3 * a * a / tot:.4f}")
    print(f"  even under the exchange of the tetrahedra (s): {6 * s * s / tot:.4f}")
    print(f"  odd under the exchange of the tetrahedra (t):  {6 * t * t / tot:.4f}")
    print(f"  s/a = {s / a:+.6f}   t/a = {t / a:+.6f}")
    print("  (Koide, arXiv:0705.2275, eq. (3.11): z_eta = -0.479824, z_pi = 0.519393)")

    print()
    print("Angle delta = atan2(t, s):")
    print(f"  delta = {delta:.6f} +- {d_err:.6f} rad")
    print(f"  2/9 + 2 pi/3       = {2 / 9 + 2 * math.pi / 3:.6f}")
    print(f"  3 pi/4 (m_e = 0)   = {3 * math.pi / 4:.6f}")
    eps = 3 * math.pi / 4 - delta
    print(f"  eps = 3 pi/4 - delta = {eps:.6f} rad = {math.degrees(eps):.3f} deg"
          f"   (pi/12 - 2/9 = {math.pi / 12 - 2 / 9:.6f})")
    lhs = math.sqrt(M_E) / a
    print(f"  sqrt(m_e)/a = {lhs:.6f};  1 - cos(eps) + sin(eps) = "
          f"{1 - math.cos(eps) + math.sin(eps):.6f}  (exact only if Koide is exact)")
    beta = 2 * (delta - 2 * math.pi / 3) - math.pi / 6
    print(f"  Koide's breaking angle beta = 2 theta - pi/6 = {math.degrees(beta):.4f} deg"
          "  (paper: -4.5355 deg)")

    print()
    print("Limit of a massless axis state with Koide exact: s = -a/2, |t| = a/2")
    print(f"  m_tau/m_mu -> (2+sqrt 3)^2 = {(2 + math.sqrt(3)) ** 2:.4f};"
          f"  observed {M_TAU / M_MU:.4f}")

    print()
    print("The other two ways to put a lepton on the axis (same matrix, delta shifted by 2pi/3):")
    for name, (ax, lo, hi) in {"muon": (M_MU, M_E, M_TAU), "tau": (M_TAU, M_E, M_MU)}.items():
        a2, s2, t2 = decompose(ax, lo, hi)
        print(f"  {name:5s} on the axis: s/a = {s2 / a2:+.4f}  t/a = {t2 / a2:+.4f}"
              f"   delta = {math.atan2(t2, s2):+.4f}")

    print()
    print("Control (FHQM/KoidePotential.lean, general_even_Q): Q at a stationary point of")
    print("W = A s^2 + B q + C s^3 + D s q is 2A/B - 3C/D.  Numerical check on a solved example:")
    check_general()


def check_general():
    """Solve the stationarity equations for chosen couplings and compare Q with 2A/B - 3C/D."""
    A, B, C, D = 0.07, 0.5, -1.0 / 9, 0.5
    s = -B / D
    q = -(2 * A * s + 3 * C * s * s) / D
    # any point with this s and q is stationary; take a point on that circle
    a = s / 3
    r2 = (q - s * s / 3) * 2 / 3          # r^2 with x_k = a + r cos(phi + 2 pi k/3)
    r = math.sqrt(r2)
    phi = 0.7
    xs = [a + r * math.cos(phi + 2 * math.pi * k / 3) for k in range(3)]

    def grad(x, y, z):
        ss, qq = x + y + z, x * x + y * y + z * z
        return 2 * A * ss + 2 * B * x + 3 * C * ss * ss + D * (qq + 2 * ss * x)

    g = [grad(xs[0], xs[1], xs[2]), grad(xs[1], xs[0], xs[2]), grad(xs[2], xs[0], xs[1])]
    Q = sum(v * v for v in xs) / sum(xs) ** 2
    print(f"  couplings A={A}, B={B}, C={C:.4f}, D={D}: gradient = "
          + ", ".join(f"{v:+.1e}" for v in g))
    print(f"  Q = {Q:.6f},  2A/B - 3C/D = {2 * A / B - 3 * C / D:.6f}"
          f"   (with A = 0 it would be {-3 * C / D:.6f})")
    assert max(abs(v) for v in g) < 1e-12 and abs(Q - (2 * A / B - 3 * C / D)) < 1e-12


if __name__ == "__main__":
    main()
