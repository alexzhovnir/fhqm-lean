"""Record 109: delta* from m_mu/m_e with Q = 2/3 exact; deviation from 2/9 vs closed list."""
from mpmath import mp, mpf, sqrt, cos, pi, findroot, log
mp.dps = 30
R, sR = mpf('206.7682830'), mpf('0.0000046')      # CODATA m_mu/m_e
mtau_me = mpf('1776.86') / mpf('0.51099895')
alpha = 1 / mpf('137.035999177')
c = sqrt(2)


def ratio(d):   # m_mu/m_e for c = sqrt2; labels as in record 108: e at k=1, mu at k=2 (theta = d + 2pi k/3)
    e = 1 + c * cos(d + 2 * pi / 3); mu = 1 + c * cos(d + 4 * pi / 3)
    return (mu / e) ** 2


# record 108 unreduced phase was 2.3166 = 2pi/3 + 0.2222 for the e-label; here use reduced delta with
# tau at k=0, e at k=1? check which assignment reproduces the data
def solve(Rv):
    return findroot(lambda d: ratio(d) - Rv, mpf('0.2222'))


d0 = solve(R); d1 = solve(R + sR)
print('delta* =', mp.nstr(d0, 15), ' +-', mp.nstr(abs(d1 - d0), 3))
# check tau prediction
tau = (1 + c * cos(d0)) ** 2 / (1 + c * cos(d0 + 2 * pi / 3)) ** 2
print('implied m_tau =', mp.nstr(tau * mpf('0.51099895'), 10), 'MeV (k=0 is tau)')
D = d0 - mpf(2) / 9; Drel = D / (mpf(2) / 9)
print('Delta =', mp.nstr(D, 6), ' Delta_rel =', mp.nstr(Drel, 6), ' rel. precision of Delta:',
      mp.nstr(abs(d1 - d0) / abs(D), 3))
X = {'alpha': alpha, 'alpha/pi': alpha / pi, 'alpha^2': alpha**2, '(alpha/pi)^2': (alpha / pi)**2,
     'alpha^3': alpha**3, '(alpha/pi)^3': (alpha / pi)**3, 'me/mmu': 1 / R, 'me/mtau': 1 / mtau_me,
     '(me/mmu)^2': 1 / R**2, 'alpha*me/mmu': alpha / R}
ks = [mpf(1)/4, mpf(1)/3, mpf(1)/2, mpf(2)/3, 1, mpf(3)/2, 2, 3, 4]
hits = 0
for n, x in X.items():
    q = abs(Drel) / x
    best = min(ks, key=lambda k: abs(log(q / k)))
    dev = q / best - 1
    hit = abs(dev) < 0.02
    hits += hit
    print(f'  {n:13} |Drel|/X = {mp.nstr(q, 6):>12}  nearest k = {mp.nstr(best, 4):>6}  dev = {float(dev):+.4f}  hit2% = {hit}')
print('hits:', hits)
