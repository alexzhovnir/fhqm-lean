"""Record 111: tau mass under exact Q=2/3 vs exact delta=2/9 (e, mu masses taken as exact)."""
from mpmath import mp, mpf, sqrt, cos, pi, findroot, acos
mp.dps = 40
me, mmu = mpf('0.51099895000'), mpf('105.6583755')
tau_pdg, s_pdg = mpf('1776.93'), mpf('0.09')

def Q(mt):
    return (me + mmu + mt) / (sqrt(me) + sqrt(mmu) + sqrt(mt))**2

def brannen(mt):
    r = [sqrt(mt), sqrt(me), sqrt(mmu)]            # k = 0 tau, 1 e, 2 mu
    a = sum(r) / 3
    x = [ri / a - 1 for ri in r]                  # c cos(delta + 2 pi k/3)
    re = sum(x[k] * cos(2*pi*k/3) for k in range(3)) * 2 / 3
    im = -sum(x[k] * mp.sin(2*pi*k/3) for k in range(3)) * 2 / 3
    c = sqrt(re**2 + im**2)
    d = mp.atan2(im, re)
    return c, d

# H_Q
mtQ = findroot(lambda m: Q(m) - mpf(2)/3, 1777)
cQ, dQ = brannen(mtQ)
# which representative of delta: reduce to [0, pi/3] via delta -> -delta, delta + 2pi/3
def reduce(d):
    best = None
    for s in (1, -1):
        for k in range(-3, 4):
            v = s*d + 2*pi*k/3
            if 0 <= v <= pi/3:
                best = (v, s, k)
    return best
red, s, k = reduce(dQ)
print('H_Q : m_tau =', mp.nstr(mtQ, 12), ' delta_red =', mp.nstr(red, 12), ' c =', mp.nstr(cQ, 12))
# H_delta: fix reduced delta = 2/9 exactly, solve for m_tau
def dred(m):
    c, d = brannen(m)
    return reduce(d)[0] - mpf(2)/9
mtD = findroot(dred, mtQ)
cD, _ = brannen(mtD)
print('H_d : m_tau =', mp.nstr(mtD, 12), ' Q =', mp.nstr(Q(mtD), 12), ' c^2 =', mp.nstr(cD**2, 12))
print('diff H_d - H_Q =', mp.nstr(mtD - mtQ, 6), 'MeV')
ddm = (dred(mtQ + mpf('0.001')) - dred(mtQ - mpf('0.001'))) / mpf('0.002')
print('d delta / d m_tau =', mp.nstr(ddm, 6), 'per MeV;  dQ/dm =',
      mp.nstr((Q(mtQ + mpf('0.001')) - Q(mtQ - mpf('0.001'))) / mpf('0.002'), 6))
for name, m in (('H_Q', mtQ), ('H_d', mtD)):
    print(name, 'pull vs PDG =', mp.nstr((tau_pdg - m) / s_pdg, 4), 'sigma')
for sig in ('0.05', '0.01'):
    sg = mpf(sig)
    print(f'future sigma={sig}: 3-sigma window where BOTH alive: [{mp.nstr(max(mtQ, mtD) - 3*sg, 8)}, {mp.nstr(min(mtQ, mtD) + 3*sg, 8)}]',
          ' separation =', mp.nstr(abs(mtD - mtQ) / sg, 4), 'sigma')
