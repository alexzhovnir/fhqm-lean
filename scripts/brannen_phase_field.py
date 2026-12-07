"""Record 108: drift signature if the Brannen phase is a field (Q fixed)."""
import numpy as np

me, mmu, mtau = 0.51099895, 105.6583755, 1776.86
r = np.sqrt([me, mmu, mtau])
a = r.mean()
z = 2 * sum(r[k] * np.exp(-2j * np.pi * k / 3) for k in range(3)) / (3 * a)
c, d = abs(z), np.angle(z)
print(f'fit: c = {c:.6f}, delta (unreduced) = {d:.6f}')
th = d + 2 * np.pi * np.arange(3) / 3
f = 1 + c * np.cos(th)
print('reconstructed sqrt(m)/a vs data:', np.round(f, 5), np.round(r / a, 5))
s = 2 * (-c * np.sin(th)) / f          # d ln m_k / d delta, a and c fixed
for n, v in zip(('e', 'mu', 'tau'), s):
    print(f'  s_{n} = d ln m / d delta = {v:+.4f}')
# numeric check by finite difference
h = 1e-7
mp = (a * (1 + c * np.cos(th + h)))**2; mm = (a * (1 + c * np.cos(th - h)))**2
print('  finite-difference check:', np.allclose(s, (np.log(mp) - np.log(mm)) / (2 * h), rtol=1e-5))
Q = lambda m: m.sum() / np.sqrt(m).sum()**2
print('  Q before / after rotation by 1e-3:', Q(r**2), Q((a * (1 + c * np.cos(th + 1e-3)))**2))
R = (s[2] - s[1]) / (s[1] - s[0])
print(f'  R = dln(m_tau/m_mu)/dln(m_mu/m_e) = {R:+.5f}  (independent of a)')
# bound from clocks: |d ln(m_e/m_p)/dt| < ~1.6e-16 /yr (PTB 2014, 1 sigma ~1.6e-16)
for lim in (1.6e-16, 2.1e-17):
    print(f'  if |dln m_e/dt| < {lim:.1e}/yr and only delta drifts: |d delta/dt| < {lim/abs(s[0]):.2e}/yr')
