#!/usr/bin/env python3
"""pure_phase_candidates.py -- record 101: geometric (pure-phase) candidates for the missing turn psi.
Hyperboloid model of velocity space (curvature -1); angles measured from tangent vectors.  numpy only."""
import numpy as np

mink = lambda a, b: a[0] * b[0] - a[1] * b[1] - a[2] * b[2]
def point(r, phi):            # point at hyperbolic distance r from the origin in direction phi
    return np.array([np.cosh(r), np.sinh(r) * np.cos(phi), np.sinh(r) * np.sin(phi)])
def angle_at(P, A, B):        # angle at P between geodesics PA and PB
    ta = A - mink(A, P) * P
    tb = B - mink(B, P) * P
    c = -mink(ta, tb) / np.sqrt(mink(ta, ta) * mink(tb, tb))
    return np.arccos(np.clip(c, -1, 1))
def area(A, B, C):
    return np.pi - angle_at(A, B, C) - angle_at(B, C, A) - angle_at(C, A, B)

y = np.log(np.sqrt(3)); u = 2 * np.pi / 3
O = point(0, 0)
E1 = point(y, np.pi)            # initial electron (photon along 0)
E2 = point(y, u + np.pi)        # final electron (photon along u)
F = point(y, u)                 # finite point on the ray towards the scattered photon
E3 = point(y, 2 * u + np.pi)
delta, psi, win = 0.2222248, np.pi / 12 - 0.2222248, 3e-5
cands = {
    "G1 half Wigner angle per link (record 80)": 0.059951 / 2,
    "G2 half area (E1, O, E2)": area(E1, O, E2) / 2,
    "G3 half area of ring triangle / 3": area(E1, E2, E3) / 2 / 3,
    "G4 half area (E1, O, F), F towards the photon": area(E1, O, F) / 2,
    "G5 half Thomas holonomy of the ring": area(E1, E2, E3) / 2,
}
print("check: item-10 triangle (E1, O, photon) area -> pi/6 as the finite vertex recedes:",
      [round(area(E1, O, point(R, u)), 6) for R in (4, 8, 12)], round(np.pi / 6, 9))
print("needed: psi = %.6f, delta = %.6f, window %.0e" % (psi, delta, win))
for k, g in cands.items():
    hits = [name for name, val in (("g=psi", g - psi), ("pi/12-g=delta", np.pi / 12 - g - delta), ("g=delta", g - delta)) if abs(val) < win]
    print("  %-48s g = %.6f   g-psi = %+.6f   hit: %s" % (k, g, g - psi, hits or "none"))
