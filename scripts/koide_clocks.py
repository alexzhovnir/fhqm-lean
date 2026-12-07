"""Record 115: clock readings of Koide (Ch1-Ch4)."""
import numpy as np
me, mmu, mt, smt = 0.51099895, 105.6583755, 1776.93, 0.09
x = np.sqrt([me, mmu, mt])
Q = lambda m: m.sum() / np.sqrt(m).sum()**2
m = np.array([me, mmu, mt])
# Ch1: fit a, b from Brannen form; AC power b^2/2 vs DC a^2
a = x.mean(); b = np.sqrt(2 * ((x - a)**2).mean())
print(f'Ch1: a^2 = {a*a:.6f}, b^2/2 = {b*b/2:.6f}, ratio = {b*b/2/(a*a):.7f}')
# Ch2: population sigma vs mean
print(f'Ch2: sigma/mu = {x.std()/x.mean():.7f},  g2 = <x^2>/<x>^2 = {np.mean(x**2)/np.mean(x)**2:.7f}')
# Ch3: detuning bound
dQ = (Q(m + [0, 0, 1e-3]) - Q(m - [0, 0, 1e-3])) / 2e-3 * smt
q = Q(m); w = 1 / (3 * q)
print(f'Ch3: Q = {q:.8f} +- {dQ:.1e};  2w-1 = Delta/g ~ {2*w-1:.2e};  3-sigma bound |Delta/g| < {abs(2*w-1)+1.5*3*dQ:.1e}')
# Ch4: Kuramoto critical coupling for 3 oscillators
def locked(om, K, T=4000, dt=None):
    om = om - om.mean(); dt = dt or 0.05 / max(abs(om).max(), K)
    th = np.zeros(3)
    n = int(T / max(abs(om).max(), K) / dt) if False else 200000
    for i in range(n):
        th += dt * (om + K / 3 * np.sin(th[None, :] - th[:, None]).sum(1))
    v = om + K / 3 * np.sin(th[None, :] - th[:, None]).sum(1)
    return np.ptp(v) < 1e-6 * max(abs(om).max(), 1)
def Kc_exact(om):
    # locked state: om_i - mean = K r sin(psi - th_i) -> need r K >= max|om_i - mean|; solve self-consistently
    d = om - om.mean()
    def exists(K):
        # r must satisfy r = (1/3) sum sqrt(1 - (d_i/(K r))^2) (stable branch); find any r in (0,1]
        rs = np.linspace(1e-6, 1, 200001)
        ok = np.abs(d).max() <= K * rs
        f = np.where(ok, np.mean(np.sqrt(np.clip(1 - (d[:, None] / (K * rs))**2, 0, 1)), 0) - rs, -1)
        return (f >= 0).any()
    lo, hi = 1e-9 * np.abs(d).max(), 10 * np.abs(d).max()
    for _ in range(80):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if exists(mid) else (mid, hi)
    return hi
targets = {'2/9': 2/9, '1/3': 1/3, '1/2': .5, '2/3': 2/3, '1': 1, 'sqrt2': 2**.5, '2': 2}
for name, om in (('A: omega ~ sqrt m', x), ('B: omega ~ m', m)):
    Kc = Kc_exact(om)
    for norm_name, norm in (('mean', om.mean()), ('spread(max-min)', np.ptp(om))):
        r = Kc / norm
        near = min(targets.items(), key=lambda t: abs(r / t[1] - 1))
        print(f'Ch4 {name}: Kc/{norm_name} = {r:.5f}  nearest {near[0]} ({100*(r/near[1]-1):+.2f}%)')
