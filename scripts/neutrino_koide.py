"""Record 105: Koide Q = 2/3 for neutrinos; 'second triangle' phases (closed list).
Data: NuFIT 6.0 (arXiv:2410.05380v2, Table 1, IC24 with SK-atm):
  NO: dm21 = 7.49 +- 0.19 e-5, dm31 = +2.513 (-0.019 +0.021) e-3
  IO: dm21 = 7.49 +- 0.19 e-5, dm32 = -2.484 +- 0.020 e-3   (IO disfavoured, dchi2 = 6.1)
DESI DR2 + CMB (LCDM): sum < 0.0642 eV (95%); KATRIN 2025: m_beta < 0.45 eV (90%).
"""
import itertools
import numpy as np



def brentq(f, a, b, n=200):
    fa = f(a)
    for _ in range(n):
        m = 0.5 * (a + b); fm = f(m)
        if fa * fm <= 0: b = m
        else: a, fa = m, fm
    return 0.5 * (a + b)


D21, D31, D32 = 7.49e-5, 2.513e-3, 2.484e-3
sD21, sD31, sD32 = 0.19e-5, 0.020e-3, 0.020e-3


def masses(ml, order):
    if order == 'NO':
        return np.array([ml, np.sqrt(ml**2 + D21), np.sqrt(ml**2 + D31)])
    m2 = np.sqrt(ml**2 + D32)
    return np.array([np.sqrt(m2**2 - D21), m2, ml])   # (m1, m2, m3), m3 lightest


def Q(m, s):
    return m.sum() / (np.dot(s, np.sqrt(m)))**2


print('Part 1: Q = 2/3 with sign choices; lightest mass in [0, 1] eV')
grid = np.concatenate([[0], np.logspace(-6, 0, 4000)])
for order in ('NO', 'IO'):
    for s in [(1, 1, 1), (-1, 1, 1), (1, -1, 1), (1, 1, -1)]:
        s = np.array(s, float)
        q = np.array([Q(masses(x, order), s) for x in grid])
        qmax = q.max()
        sols = []
        for i in range(len(grid) - 1):
            if (q[i] - 2/3) * (q[i+1] - 2/3) < 0:
                x = brentq(lambda t: Q(masses(t, order), s) - 2/3, grid[i], grid[i+1])
                m = masses(x, order)
                sols.append((x, m.sum(), np.sqrt(np.dot(m**2, [0.68, 0.30, 0.022]))))
        txt = '; '.join(f'm_light={a:.6f} eV, sum={b:.5f} eV' for a, b, _ in sols) or 'no solution'
        print(f'  {order} signs={s.astype(int)}  Q(0)={q[0]:.4f} Qmax={qmax:.4f}  -> {txt}')

print('\nPart 2: closed list of neutrino phases (c = sqrt 2)')
de = 0.2222248
r_NO, sr_NO = D21 / D31, D21 / D31 * np.hypot(sD21 / D21, sD31 / D31)
r_IO, sr_IO = D21 / D32, D21 / D32 * np.hypot(sD21 / D21, sD32 / D32)
print(f'  data: r_NO = {r_NO:.5f} +- {sr_NO:.5f};  r_IO = {r_IO:.5f} +- {sr_IO:.5f}')
cands = {'F1 d_e': de, 'F2 d_e+pi/12': de + np.pi/12, 'F3 pi/12-d_e': np.pi/12 - de,
         'F4 pi/6-d_e': np.pi/6 - de}
for name, d in cands.items():
    sq = np.array([1 + np.sqrt(2) * np.cos(d + 2*np.pi*k/3) for k in range(3)])
    m = np.sort(sq**2)                          # relative masses, ascending
    rNO = (m[1]**2 - m[0]**2) / (m[2]**2 - m[0]**2)
    rIO = (m[2]**2 - m[1]**2) / (m[2]**2 - m[0]**2)
    # absolute scale from the large splitting (NO: dm31; IO: |dm32| ~ m_c^2 - m_a^2)
    scaleNO = np.sqrt(D31 / (m[2]**2 - m[0]**2)); mNO = m * scaleNO
    scaleIO = np.sqrt(D32 / (m[2]**2 - m[0]**2)); mIO = m * scaleIO
    print(f'  {name:14} sqrt-m signs={np.sign(sq).astype(int)} ratios={np.round(m/m[2],5)}')
    print(f'      NO: r={rNO:.5f} pull={(rNO-r_NO)/sr_NO:+.2f} sigma; masses={np.round(mNO,5)} eV, sum={mNO.sum():.5f}')
    print(f'      IO: r={rIO:.5f} pull={(rIO-r_IO)/sr_IO:+.2f} sigma; masses={np.round(mIO,5)} eV, sum={mIO.sum():.5f}')

# For the surviving candidate, effective beta-decay mass with NuFIT angles (from memory-free check:
# |Ue1|^2, |Ue2|^2, |Ue3|^2 from s12^2 ~ 0.307, s13^2 ~ 0.0220; approximate, labelled in record)

# Added after the pre-registration: JUNO 207.2 days (arXiv:2609.37895, abstract):
# dm21 = 7.388 +- 0.078 e-5, dm31(NO) = +2.509 (+0.027 -0.025) e-3  (Daya Bay constraint used)
print('\nPart 3 (data added after the record): JUNO 2026')
dF2 = de + np.pi / 12
sq = np.array([1 + np.sqrt(2) * np.cos(dF2 + 2*np.pi*k/3) for k in range(3)])
m = np.sort(sq**2); rF2 = (m[1]**2 - m[0]**2) / (m[2]**2 - m[0]**2)
for lab, d21, s21, d31, s31 in [('JUNO alone', 7.388e-5, 0.078e-5, 2.509e-3, 0.026e-3),
                                ('JUNO dm21 + NuFIT dm31', 7.388e-5, 0.078e-5, 2.513e-3, 0.020e-3),
                                ('NuFIT 6.0 alone', D21, sD21, D31, sD31)]:
    r = d21 / d31; sr = r * np.hypot(s21 / d21, s31 / d31)
    print(f'  {lab:24} r = {r:.5f} +- {sr:.5f};  F2 r = {rF2:.5f}; pull = {(rF2 - r)/sr:+.2f} sigma;'
          f' F2 predicts dm21 = {rF2*d31*1e5:.3f}e-5')
# minimal NO sum for comparison
print('  minimal NO sum (m1 = 0):', round(float(masses(0, 'NO').sum()), 5), 'eV')
