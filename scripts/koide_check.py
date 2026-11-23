#!/usr/bin/env python3
"""Numerical check of the Koide relation for charged leptons, with experimental errors.

Masses in MeV (PDG 2024 summary table, checked 2026-11-23). Standard library only.
Run: python3 scripts/koide_check.py
"""
import math

ME, MMU, MTAU = 0.51099895000, 105.6583755, 1776.93
D_MTAU = 0.09  # the tau mass dominates the uncertainty


def koide_q(a, b, c):
    return (a + b + c) / (math.sqrt(a) + math.sqrt(b) + math.sqrt(c)) ** 2


def solve_mtau():
    """m_tau predicted from Q = 2/3 given m_e and m_mu (bisection)."""
    f = lambda x: koide_q(ME, MMU, x) - 2 / 3
    lo, hi = 1500.0, 2000.0
    assert f(lo) * f(hi) < 0
    for _ in range(200):
        mid = (lo + hi) / 2
        if f(lo) * f(mid) <= 0:
            hi = mid
        else:
            lo = mid
    return lo


def main():
    q = koide_q(ME, MMU, MTAU)
    q_lo, q_hi = koide_q(ME, MMU, MTAU - D_MTAU), koide_q(ME, MMU, MTAU + D_MTAU)
    print(f"Q(e, mu, tau)        = {q:.7f}   (2/3 = {2/3:.7f}, Q - 2/3 = {q - 2/3:+.2e})")
    print(f"Q for m_tau -/+ 1 sigma: {q_lo:.7f} .. {q_hi:.7f}")
    pred = solve_mtau()
    print(f"m_tau from Q = 2/3   = {pred:.3f} MeV  (measured {MTAU} +/- {D_MTAU}; "
          f"{(pred - MTAU) / D_MTAU:+.1f} sigma)")
    # angle with the diagonal (1,1,1): Q = 2/3  <=>  45 degrees
    cos2 = 1 / (3 * q)
    print(f"angle with (1,1,1)   = {math.degrees(math.acos(math.sqrt(cos2))):.5f} deg")
    # three-fold form sqrt(m_k) = M (1 + sqrt2 cos(theta + 2 pi k / 3)); here the amplitude is
    # fixed to sqrt2 (Koide assumed exact), unlike quark_angles.py, which fits it
    roots = [math.sqrt(x) for x in (ME, MMU, MTAU)]
    m = sum(roots) / 3
    theta = math.acos((roots[2] / m - 1) / math.sqrt(2))
    print(f"theta                = {theta:.6f}   (2/9 = {2/9:.6f})")
    r = sorted((1 + math.sqrt(2) * math.cos(2 / 9 + 2 * math.pi * k / 3)) ** 2 for k in range(3))
    print("zero-parameter ratios (Q = 2/3, theta = 2/9):")
    print(f"  m_mu / m_e   = {r[1] / r[0]:.4f}   measured {MMU / ME:.4f}   "
          f"rel. dev. {r[1] / r[0] / (MMU / ME) - 1:+.1e}")
    print(f"  m_tau / m_mu = {r[2] / r[1]:.5f}  measured {MTAU / MMU:.5f}  "
          f"rel. dev. {r[2] / r[1] / (MTAU / MMU) - 1:+.1e}")


if __name__ == "__main__":
    main()
