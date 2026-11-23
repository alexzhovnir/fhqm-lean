#!/usr/bin/env python3
"""Predictions for the tau mass from the two empirical lepton relations.

  (A) Koide:        Q(e, mu, tau) = 2/3
  (B) three-fold angle: theta(e, mu, tau) = 2/9,
      where sqrt(m_k) = M (1 + a cos(theta + 2 pi k / 3)).

Inputs: m_e, m_mu (PDG-2024-like values entered from memory -- VERIFY before quoting).
Standard library only.  Run: python3 scripts/koide_predictions.py
"""
import math

ME, D_ME = 0.51099895000, 1.5e-10
MMU, D_MMU = 105.6583755, 2.3e-6
MTAU, D_MTAU = 1776.93, 0.09


def koide_q(a, b, c):
    return (a + b + c) / (math.sqrt(a) + math.sqrt(b) + math.sqrt(c)) ** 2


def theta(a, b, c):
    x = [math.sqrt(v) for v in (a, b, c)]
    m = sum(x) / 3
    d = [xi / m - 1 for xi in x]
    amp = math.sqrt(2 / 3 * sum(di * di for di in d))
    return math.acos(max(d) / amp)


def bisect(f, lo=1700.0, hi=1850.0):
    assert f(lo) * f(hi) < 0
    for _ in range(200):
        mid = (lo + hi) / 2
        if f(lo) * f(mid) <= 0:
            hi = mid
        else:
            lo = mid
    return lo


def predict(rel, me=ME, mmu=MMU):
    if rel == "A":
        return bisect(lambda t: koide_q(me, mmu, t) - 2 / 3)
    return bisect(lambda t: theta(me, mmu, t) - 2 / 9)


def main():
    for rel, name in (("A", "Q = 2/3      "), ("B", "theta = 2/9  ")):
        p = predict(rel)
        err = math.hypot(predict(rel, mmu=MMU + D_MMU) - p, predict(rel, me=ME + D_ME) - p)
        print(f"({rel}) {name}: m_tau = {p:.5f} +/- {err:.5f} MeV   "
              f"(measured {MTAU} +/- {D_MTAU}: {(p - MTAU) / D_MTAU:+.2f} sigma)")
    a, b = predict("A"), predict("B")
    print(f"(A) - (B) = {a - b:.5f} MeV: a tau-mass measurement to ~0.001 MeV would separate them")
    r = sorted((1 + math.sqrt(2) * math.cos(2 / 9 + 2 * math.pi * k / 3)) ** 2 for k in range(3))
    meas = MMU / ME
    sig = meas * math.hypot(D_ME / ME, D_MMU / MMU)
    print(f"(A) and (B) both exact would force m_mu/m_e = {r[1] / r[0]:.6f}; measured "
          f"{meas:.7f} +/- {sig:.1e}  ->  {(r[1] / r[0] - meas) / sig:.0f} sigma: "
          f"they cannot both be exact")


if __name__ == "__main__":
    main()
