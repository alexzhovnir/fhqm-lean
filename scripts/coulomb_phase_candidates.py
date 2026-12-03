#!/usr/bin/env python3
"""coulomb_phase_candidates.py -- record 102: Coulomb-phase candidates for the missing turn psi (mpmath)."""
from mpmath import mp, mpf, gamma, arg, log, sin, pi
mp.dps = 30
alpha = mpf(1) / mpf('137.035999177')
psi = pi / 12 - mpf('0.2222248')
u = 2 * pi / 3
beta = mpf(1) / 2
brel = 2 * beta / (1 + beta**2)
def s0(eta): return arg(gamma(1 + 1j * eta))
c = {
    "K1 eta ln sin^2(u/2), eta = alpha/beta": (alpha / beta) * log(sin(u / 2)**2),
    "K2 eta ln sin^2(u/2), eta = alpha/beta_rel": (alpha / brel) * log(sin(u / 2)**2),
    "K3 2 sigma0, eta = alpha/beta": 2 * s0(alpha / beta),
    "K4 2 sigma0, eta = alpha/beta_rel": 2 * s0(alpha / brel),
    "K5 2 sigma0 - eta ln sin^2(u/2), eta = alpha/beta": 2 * s0(alpha / beta) - (alpha / beta) * log(sin(u / 2)**2),
}
print("psi = %.6f  (= %.3f alpha)" % (psi, psi / alpha))
for k, v in c.items():
    print("  %-52s %+.6f   |K|-psi = %+.6f   hit: %s" % (k, v, abs(v) - psi, abs(abs(v) - psi) < 3e-5))
