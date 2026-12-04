"""Record 104: coined quantum walk on the triangle (6 states), Brannen (c, delta) of its spectra."""
import numpy as np

w = np.exp(2j * np.pi / 3)


def brannen(x):
    x = np.asarray(x, float)
    a = x.mean()
    z = 2 * sum(x[k] * w ** (-k) for k in range(3)) / (3 * a)   # = c e^{i delta}
    c, d = abs(z), np.angle(z)
    # reduce: delta defined up to sign and shifts by 2pi/3 -> [0, pi/3]
    d = d % (2 * np.pi / 3)
    d = min(d, 2 * np.pi / 3 - d)
    return c, d


def check(x):
    a = np.mean(x); c, d = brannen(x)
    rec = [a * (1 + c * np.cos(d + 2 * np.pi * k / 3)) for k in range(3)]
    return sorted(rec), sorted(x)


def walk(theta, phi=0.0):
    C = np.array([[np.cos(theta), np.sin(theta)], [np.sin(theta), -np.cos(theta)]])
    # shift: coin 0 moves +1, coin 1 moves -1; flux phi per full turn split over edges
    S = np.zeros((6, 6), complex)
    for n in range(3):
        S[2 * ((n + 1) % 3) + 0, 2 * n + 0] = np.exp(1j * phi / 3)
        S[2 * ((n - 1) % 3) + 1, 2 * n + 1] = np.exp(-1j * phi / 3)
    return S @ np.kron(np.eye(3), C)


def band(theta, phi=0.0):
    om = []
    for k in range(3):
        Sk = np.diag([np.exp(-1j * (2 * np.pi * k / 3 - phi / 3)), np.exp(1j * (2 * np.pi * k / 3 - phi / 3))])
        C = np.array([[np.cos(theta), np.sin(theta)], [np.sin(theta), -np.cos(theta)]])
        ev = np.linalg.eigvals(Sk @ C)
        om.append(max(np.angle(ev)))   # upper eigenphase
    return np.array(om)


# consistency: momentum blocks reproduce the full 6x6 spectrum
for th in [np.pi / 4]:
    full = np.sort(np.angle(np.linalg.eigvals(walk(th))))
    blocks = []
    for k in range(3):
        Sk = np.diag([np.exp(-1j * 2 * np.pi * k / 3), np.exp(1j * 2 * np.pi * k / 3)])
        C = np.array([[np.cos(th), np.sin(th)], [np.sin(th), -np.cos(th)]])
        blocks += list(np.angle(np.linalg.eigvals(Sk @ C)))
    print('block check', np.allclose(full, np.sort(blocks)))

print('reconstruct check', np.allclose(*check([0.3, 1.7, 2.2])))
print('lepton check (c, delta):', brannen(np.sqrt([0.51099895, 105.6583755, 1776.86])))

hits = 0
names = {np.pi/8: 'pi/8', np.pi/6: 'pi/6', np.pi/4: 'pi/4', np.pi/3: 'pi/3', 3*np.pi/8: '3pi/8'}
for th, nm in names.items():
    om = band(th)
    for lab, x in (('M1 omega', om), ('M2 1-cos', 1 - np.cos(om))):
        c, d = brannen(x)
        hit = abs(c - np.sqrt(2)) < 1e-3 * np.sqrt(2) and abs(d - 2 / 9) < 1e-3
        hits += hit
        print(f'theta={nm:5} {lab:9} x={np.round(x, 5)}  c={c:.5f}  delta={d:.5f}  hit={hit}')
print('hits:', hits, 'of 10')

# E3 (not counted): with flux, delta varies continuously
print('\nE3 flux scan at Hadamard, M1:')
for phi in [0, 0.3, 0.6, 1.0, 2.0]:
    print(f'  phi={phi}: c,delta =', np.round(brannen(band(np.pi / 4, phi)), 5))

# Post-hoc variant (NOT pre-registered): SU(2) coin, det = +1, so eigenphases come in pairs +-omega
print('\nPost-hoc: SU(2) coin R(theta)')
for th, nm in names.items():
    R = np.array([[np.cos(th), np.sin(th)], [-np.sin(th), np.cos(th)]])
    om = []
    for k in range(3):
        Sk = np.diag([np.exp(-2j * np.pi * k / 3), np.exp(2j * np.pi * k / 3)])
        om.append(abs(np.angle(np.linalg.eigvals(Sk @ R))).max())
    om = np.array(om)
    for lab, x in (('M1 omega', om), ('M2 1-cos', 1 - np.cos(om))):
        c, d = brannen(x)
        print(f'theta={nm:5} {lab:9} x={np.round(x, 5)}  c={c:.5f}  delta={d:.5f}')
