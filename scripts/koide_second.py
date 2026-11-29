#!/usr/bin/env python3
"""The second number of the charged-lepton spectrum: what the data say and which proposals survive.

The three masses give two pure numbers.  One is Koide's Q = 2/3.  The second fixes the position on
the Koide circle (the angle delta in sqrt(m_k) ~ 1 + sqrt2 cos(delta + 2 pi k/3)).

1. The target: the relations (A) Q = 2/3 and (B) delta = 2/9 predict the tau mass from m_e, m_mu;
   how well they agree with each other and with experiment.
2. The size of the mismatch between (A) and (B) in natural units (pre-registered scales).
3. Published derivations of the second number, tested:
     Sumino, arXiv:0812.2103: vacuum of tr(Phi Phi^T Phi^* Phi^+) on the Koide circle,
                               x0 = real root of 8x^3 + 4x - sqrt2 = 0, delta = pi/6 - arcsin x0;
     Koide, Phys. Lett. B 777 (2018) 131 (as quoted in arXiv:1805.09533): kappa = 1/486.
   Sumino's vacuum is re-derived here by direct numerical minimisation.
4. A near-coincidence found while reading Sumino (candidate C, registered, not believed):
     (sqrt m_tau - sqrt m_e) / sqrt(m_e + m_mu + m_tau) = 3/pi.
5. Predictions for the tau mass.

Lean counterpart: FHQM/KoideSecond.lean.  Standard library only.
"""
import math
import random
from fractions import Fraction

R2, R3, R6 = math.sqrt(2), math.sqrt(3), math.sqrt(6)
ME, D_ME = 0.51099895000, 1.5e-10          # PDG 2024, MeV
MMU, D_MMU = 105.6583755, 2.3e-6
MTAU, D_MTAU = 1776.93, 0.09
ALPHA = 1 / 137.035999084

# Scales fixed before the mismatch was computed (see docs/KOIDE_SECOND.md):
NATURAL = {"3 alpha/(2 pi)  (one-loop QED exponent)": 3 * ALPHA / (2 * math.pi),
           "(alpha/pi)^2": (ALPHA / math.pi) ** 2,
           "(3 alpha/(2 pi))^2": (3 * ALPHA / (2 * math.pi)) ** 2,
           "alpha^2": ALPHA ** 2,
           "alpha^3": ALPHA ** 3}


def delta_of(me, mm, mt):
    a, b, z = math.sqrt(me), math.sqrt(mm), math.sqrt(mt)
    return math.atan2(R3 * (b - a), 2 * z - a - b)


def q_of(me, mm, mt):
    return (me + mm + mt) / (math.sqrt(me) + math.sqrt(mm) + math.sqrt(mt)) ** 2


def r_of(me, mm, mt):
    return (math.sqrt(mt) - math.sqrt(me)) / math.sqrt(me + mm + mt)


def tau_koide(me, mm):
    a, b = math.sqrt(me), math.sqrt(mm)
    return (2 * (a + b) + math.sqrt(3 * (a * a + 4 * a * b + b * b))) ** 2


def tau_angle(me, mm, delta):
    a, b = math.sqrt(me), math.sqrt(mm)
    return ((a + b) / 2 + R3 * (b - a) / (2 * math.tan(delta))) ** 2


def tau_hexagon(me, mm):
    """(z - a)^2 = c (a^2 + b^2 + z^2) with c = 9/pi^2."""
    a, b, c = math.sqrt(me), math.sqrt(mm), 9 / math.pi ** 2
    return ((a + math.sqrt(a * a - (1 - c) ** 2 * a * a + c * (1 - c) * b * b)) / (1 - c)) ** 2


def brannen(delta):
    return [1 + R2 * math.cos(delta + 2 * math.pi * k / 3) for k in (1, 2, 0)]     # e, mu, tau


def with_error(f):
    """Value and uncertainty from the electron and muon masses."""
    v = f(ME, MMU)
    e = math.hypot(f(ME + D_ME, MMU) - v, f(ME, MMU + D_MMU) - v)
    return v, e


def section_target():
    print("1. The target")
    d, q = delta_of(ME, MMU, MTAU), q_of(ME, MMU, MTAU)
    dd = abs(delta_of(ME, MMU, MTAU + D_MTAU) - d)
    dq = abs(q_of(ME, MMU, MTAU + D_MTAU) - q)
    print(f"   measured:  Q = {q:.7f} +- {dq:.7f}  (2/3 = {2 / 3:.7f}),"
          f"  delta = {d:.7f} +- {dd:.7f}  (2/9 = {2 / 9:.7f})")
    ta, ea = with_error(tau_koide)
    tb, eb = with_error(lambda x, y: tau_angle(x, y, 2 / 9))
    print(f"   (A) Q = 2/3      ->  m_tau = {ta:.5f} +- {ea:.5f} MeV")
    print(f"   (B) delta = 2/9  ->  m_tau = {tb:.5f} +- {eb:.5f} MeV")
    print(f"   measured             m_tau = {MTAU} +- {D_MTAU} MeV")
    print(f"   -> the two predictions differ by {1e3 * (ta - tb):.2f} keV = {(ta - tb) / ta:.2e} of"
          f" the mass: {D_MTAU / (ta - tb):.0f} times closer to each other than experiment can"
          " resolve")
    dk, ek = with_error(lambda x, y: delta_of(x, y, tau_koide(x, y)))
    qb, eqb = with_error(lambda x, y: q_of(x, y, tau_angle(x, y, 2 / 9)))
    print(f"   if (A) is exact: delta = {dk:.10f} +- {ek:.1e}   = (2/9)(1 - {1 - dk / (2 / 9):.3e})")
    print(f"   if (B) is exact: Q     = {qb:.10f} +- {eqb:.1e}   = (2/3)(1 - {1 - qb / (2 / 3):.3e})")
    x = brannen(2 / 9)
    ratio_pred = (x[1] / x[0]) ** 2
    ratio_meas = MMU / ME
    d_ratio = ratio_meas * math.hypot(D_ME / ME, D_MMU / MMU)
    print(f"   both exact: m_mu/m_e = {ratio_pred:.6f}; measured {ratio_meas:.7f} +- {d_ratio:.7f}"
          f"  ({(ratio_pred - ratio_meas) / d_ratio:+.0f} sigma, relative {ratio_pred / ratio_meas - 1:+.2e})")
    print(f"      the same mismatch as a shift of the electron mass: {1e6 * (MMU / ratio_pred - ME):+.2f} eV")
    # how surprising is delta(A) so close to 2/9?
    gap = abs(dk - 2 / 9)
    for dmax in (9, 20, 50):
        fracs = {Fraction(p, qq) for qq in range(1, dmax + 1) for p in range(1, qq)
                 if 0 < p / qq < math.pi / 12}
        print(f"   chance that a number in (0, pi/12) is this close to a fraction with denominator"
              f" <= {dmax:2d} ({len(fracs):3d} of them): {len(fracs) * 2 * gap / (math.pi / 12):.1e}")
    return ta, tb, dk


def section_mismatch(dk):
    print("\n2. The mismatch between (A) and (B) in natural units")
    x = brannen(2 / 9)
    hat_mu_e = (x[1] / x[0]) ** 2
    hat_tau_mu = (x[2] / x[1]) ** 2
    eta = math.log(MMU / ME) / math.log(hat_mu_e) - 1
    d_eta = math.hypot(D_ME / ME, D_MMU / MMU) / math.log(hat_mu_e)
    print("   suppose both relations are exact for 'underlying' masses and the measured masses are")
    print("   m = (underlying mass)^(1 + eta): the form of a radiative correction with a logarithm")
    print(f"   eta = {eta:.4e} +- {d_eta:.1e}")
    for name, val in NATURAL.items():
        print(f"      eta / {name:40s} = {eta / val:+.4f}")
    print("   -> the mismatch is 2000 times smaller than a one-loop effect and of the size of a")
    print("      two-loop one, (alpha/pi)^2: it is what radiative corrections would leave over")
    td = MMU * hat_tau_mu ** (1 + eta)
    print(f"   (D) both exact up to such a correction ->  m_tau = {td:.5f} MeV")
    lo, hi = 1776.9, 1777.0
    for _ in range(100):                           # (E): 3 delta = Q on the line of the data
        mid = (lo + hi) / 2
        if 3 * delta_of(ME, MMU, mid) - q_of(ME, MMU, mid) > 0:
            lo = mid
        else:
            hi = mid
    te = (lo + hi) / 2
    print(f"   (E) one relation '3 delta = Q' instead of two ->  m_tau = {te:.5f} MeV,"
          f" Q = 3 delta = 2/3 {q_of(ME, MMU, te) - 2 / 3:+.1e}")
    return td, te


# ---------------------------------------------------------------- Sumino's vacuum
GELL = [
    [[0, 1, 0], [1, 0, 0], [0, 0, 0]], [[0, -1j, 0], [1j, 0, 0], [0, 0, 0]],
    [[1, 0, 0], [0, -1, 0], [0, 0, 0]], [[0, 0, 1], [0, 0, 0], [1, 0, 0]],
    [[0, 0, -1j], [0, 0, 0], [1j, 0, 0]], [[0, 0, 0], [0, 0, 1], [0, 1, 0]],
    [[0, 0, 0], [0, 0, -1j], [0, 1j, 0]],
    [[1 / R3, 0, 0], [0, 1 / R3, 0], [0, 0, -2 / R3]]]


def phi_matrix(oct_):
    """Phi = T^0 + sum_a oct_a lambda_a / 2 with |oct| = 1 (Koide's condition, v0 = 1)."""
    m = [[(1 / R6 if i == j else 0) for j in range(3)] for i in range(3)]
    for c, lam in zip(oct_, GELL):
        for i in range(3):
            for j in range(3):
                m[i][j] += c * lam[i][j] / 2
    return m


def v_phi3(oct_):
    """tr(Phi Phi^T Phi^* Phi^+) = sum_jk (Phi^2)_jk^2 for Hermitian Phi."""
    p = phi_matrix(oct_)
    sq = [[sum(p[i][k] * p[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
    return sum((sq[i][j] ** 2) for i in range(3) for j in range(3)).real


def normalise(v):
    n = math.sqrt(sum(c * c for c in v))
    return [c / n for c in v]


def minimise(seed, steps=4000):
    rnd = random.Random(seed)
    v = normalise([rnd.gauss(0, 1) for _ in range(8)])
    f, step = v_phi3(v), 0.3
    for _ in range(steps):
        w = normalise([c + step * rnd.gauss(0, 1) for c in v])
        fw = v_phi3(w)
        if fw < f:
            v, f = w, fw
        else:
            step = max(step * 0.985, 1e-7)
    return f, v


def eigenvalues_hermitian(p):
    """Eigenvalues of a 3x3 Hermitian matrix (trigonometric formula)."""
    tr = sum(p[i][i] for i in range(3)).real / 3
    b = [[p[i][j] - (tr if i == j else 0) for j in range(3)] for i in range(3)]
    p2 = sum(abs(b[i][j]) ** 2 for i in range(3) for j in range(3)) / 6
    det = (b[0][0] * (b[1][1] * b[2][2] - b[1][2] * b[2][1])
           - b[0][1] * (b[1][0] * b[2][2] - b[1][2] * b[2][0])
           + b[0][2] * (b[1][0] * b[2][1] - b[1][1] * b[2][0])).real
    r = max(-1.0, min(1.0, det / (2 * p2 ** 1.5)))
    phi = math.acos(r) / 3
    return sorted(tr + 2 * math.sqrt(p2) * math.cos(phi + 2 * math.pi * k / 3) for k in range(3))


def sumino_root():
    lo, hi = 0.0, 1.0
    for _ in range(200):
        mid = (lo + hi) / 2
        if 8 * mid ** 3 + 4 * mid - R2 > 0:
            hi = mid
        else:
            lo = mid
    return (lo + hi) / 2


def section_published(dk):
    print("\n3. Published derivations of the second number")
    x0 = sumino_root()
    s0 = math.sqrt(1 - x0 * x0)
    v = [(R6 + R3 * x0 - 3 * s0) / 6, (R6 - 2 * R3 * x0) / 6, (R6 + R3 * x0 + 3 * s0) / 6]
    f0 = (8 * x0 ** 4 + 8 * x0 ** 2 - 4 * R2 * x0 + 1) / 24
    print(f"   Sumino: x0 = {x0:.6f} (paper: 0.2997...), eigenvalues {v[0]:.5f}, {v[1]:.5f}, {v[2]:.5f}"
          " (paper: 0.01775, 0.2352, 0.9718)")
    best = min(minimise(seed) for seed in range(12))
    ev = eigenvalues_hermitian(phi_matrix(best[1]))
    print(f"      direct minimisation over all Hermitian Phi with Koide's condition (12 random"
          f" starts): V = {best[0]:.7f}, eigenvalues {ev[0]:.5f}, {ev[1]:.5f}, {ev[2]:.5f}")
    print(f"      formula on the family: V = v2^4 + 2 v1^2 v3^2 = (8x^4 + 8x^2 - 4 sqrt2 x + 1)/24"
          f" = {f0:.7f}")
    d_s = math.pi / 6 - math.asin(x0)
    d_k = math.acos(5 * R2 / 9) / 3
    d_meas = delta_of(ME, MMU, MTAU)
    sig = abs(delta_of(ME, MMU, MTAU + D_MTAU) - d_meas)
    kap = math.sqrt(ME * MMU * MTAU) / (math.sqrt(ME) + math.sqrt(MMU) + math.sqrt(MTAU)) ** 3
    print(f"   Koide 2018: kappa = sqrt(m_e m_mu m_tau)/(sum sqrt m)^3 = 1/486;"
          f" measured kappa * 486 = {kap * 486:.5f}")
    mz = (0.48307, 101.766, 1728.56)            # running masses at M_Z, arXiv:2009.04851, Table 3
    kap_z = math.sqrt(mz[0] * mz[1] * mz[2]) / sum(math.sqrt(v) for v in mz) ** 3
    print("      (arXiv:1805.09533 says the relation holds 'with accuracy ~ 10^-4'; we get"
          f" {100 * (kap * 486 - 1):+.2f} % for pole masses")
    print(f"       and {100 * (kap_z * 486 - 1):+.2f} % for running masses at M_Z)")
    print(f"   angle delta:   measured {d_meas:.6f} +- {sig:.6f}")
    rows = [("Sumino 2008 (algebraic)", d_s), ("Koide 2018, kappa = 1/486 (algebraic)", d_k),
            ("2/9 (empirical)", 2 / 9)]
    for name, val in rows:
        x = brannen(val)
        print(f"      {name:38s} {val:.6f}  {(val - d_meas) / sig:+9.1f} sigma;"
              f"  m_mu/m_e = {(x[1] / x[0]) ** 2:9.3f}  ({100 * ((x[1] / x[0]) ** 2 / (MMU / ME) - 1):+.3f} %)")
    print("   -> both algebraic proposals miss; 2/9 is hundreds of times closer than either.")


def section_candidate_c():
    print("\n4. A near-coincidence found on the way (candidate C; registered, not believed)")
    r = r_of(ME, MMU, MTAU)
    dr = abs(r_of(ME, MMU, MTAU + D_MTAU) - r)
    print(f"   R = (sqrt m_tau - sqrt m_e)/sqrt(m_e + m_mu + m_tau) = {r:.7f} +- {dr:.7f};"
          f"  3/pi = {3 / math.pi:.7f}  ({(3 / math.pi - r) / dr:+.2f} sigma)")
    print("      3/pi = perimeter of the inscribed hexagon / circumference of the circle"
          " = mean of cos over 30 degrees")
    tc = tau_hexagon(ME, MMU)
    d_c = delta_of(ME, MMU, tc)
    print(f"   (C) R = 3/pi  ->  m_tau = {tc:.5f} MeV, delta = {d_c:.7f},"
          f" Q = (2/3)(1 {q_of(ME, MMU, tc) / (2 / 3) - 1:+.2e})")
    print(f"      for comparison cos(pi/6 - 2/9) = {math.cos(math.pi / 6 - 2 / 9):.7f}:"
          f" (B) and (C) differ by {abs(2 / 9 - d_c):.1e} in the angle")
    print("   weight of the evidence: one number was inspected and a simple constant lies within its")
    print("   error bar; with some fifty constants of that kind between 0.9 and 1 the chance of")
    print(f"   having one within two standard deviations is about {50 * 4 * dr / 0.1:.0e} -- the same"
          " order as for 2/9")
    print("   measured directly. But (C) needs the Koide relation to fail at 4e-6, while (A) and (B)")
    print("   agree with each other to 1.4e-6: the pair (A, B) is the better supported one.")
    return tc


def main():
    ta, tb, dk = section_target()
    td, te = section_mismatch(dk)
    section_published(dk)
    tc = section_candidate_c()
    print("\n5. Predictions for the tau mass (MeV)")
    for name, val in (("(A) Q = 2/3", ta), ("(B) delta = 2/9", tb),
                      ("(E) 3 delta = Q", te),
                      ("(D) both, with a logarithmic correction", td), ("(C) R = 3/pi", tc)):
        print(f"   {name:42s} {val:.5f}   ({(val - MTAU) / D_MTAU:+.2f} sigma from {MTAU} +- {D_MTAU})")
    print(f"   (A) and (B) differ by {ta - tb:.4f} MeV, (D) lies {ta - td:.3f} MeV below (A),"
          f" (C) lies {tc - ta:.3f} MeV above:")
    print("   an error of 0.015 MeV would separate (C) from (A) and (B) at three standard deviations;")
    print("   telling (A), (B), (D), (E) apart needs 0.003 MeV or better.")
    band = [ta, tb, td, te]
    print(f"   if the two-fraction law holds:  m_tau = {(max(band) + min(band)) / 2:.3f} +-"
          f" {(max(band) - min(band)) / 2:.3f} MeV")


if __name__ == "__main__":
    main()
