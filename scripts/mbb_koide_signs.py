"""Record 116: effective 0vbb mass with Koide-fixed root signs as Majorana phases."""
import numpy as np
s12, s13 = 0.307, 0.022            # sin^2, NuFIT 6.0 (record 105)
c12, c13 = 1 - s12, 1 - s13
dm21, dm31 = 7.49e-5, 2.513e-3     # eV^2, NuFIT 6.0 NO (record 105)
m1 = 0.000364
m2, m3 = np.sqrt(m1**2 + dm21), np.sqrt(m1**2 + dm31)
r = np.array([-np.sqrt(m1), np.sqrt(m2), np.sqrt(m3)])
print(f'masses meV: {1e3*m1:.3f} {1e3*m2:.3f} {1e3*m3:.3f};  Q(signed) = {(r**2).sum()/r.sum()**2:.6f}')
d = np.linspace(0, 2*np.pi, 20001)
def mbb(s1, s2=1, s3=1):
    return np.abs(s1*c12*c13*m1 + s2*s12*c13*m2 + s3*s13*m3*np.exp(-2j*d)) * 1e3
for name, args in (('Koide signs (-,+,+)', (-1,)), ('all plus (+,+,+)', (1,)),
                   ('(-,-,+)', (-1, -1)), ('(+,-,+)', (1, -1))):
    v = mbb(*args); print(f'{name:22s} m_bb = {v.min():.3f} .. {v.max():.3f} meV')
v = mbb(-1); print('Koide signs, at delta_CP = 212 deg (from memory):', round(float(mbb(-1)[np.argmin(abs(d-np.radians(212)))]), 3), 'meV')
print('m1 term alone:', round(1e3*c12*c13*m1, 3), 'meV')
