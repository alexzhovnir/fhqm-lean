"""Record 110: Koide as sector equipartition; chiral (singlet/doublet) symmetry."""
import numpy as np
rng = np.random.default_rng(1)
s = np.ones(3) / np.sqrt(3)
K = 2 * np.outer(s, s) - np.eye(3)
Q = lambda v: (v @ v) / v.sum()**2

# identity check
v = rng.normal(size=3)
print('v.Kv == (2/3)(sum v)^2 - sum v^2:', np.isclose(v @ K @ v, 2/3 * v.sum()**2 - v @ v))
lep = np.sqrt([0.51099895, 105.6583755, 1776.86])
print('leptons: v.Kv / |v|^2 =', (lep @ K @ lep) / (lep @ lep))

# V1: for random symmetric H, sum of v.Kv over eigenbasis = Tr K = -1
H = rng.normal(size=(3, 3)); H = H + H.T
w, U = np.linalg.eigh(H)
print('V1: sum_k u_k.K u_k =', sum(U[:, k] @ K @ U[:, k] for k in range(3)), ' Tr K =', np.trace(K))

# V2: random H anticommuting with K: H = P_s A P_d + P_d A P_s
Ps = np.outer(s, s); Pd = np.eye(3) - Ps
for trial in range(5):
    A = rng.normal(size=(3, 3)); A = A + A.T
    Hc = Ps @ A @ Pd + Pd @ A @ Ps
    assert np.allclose(K @ Hc, -Hc @ K)
    w, U = np.linalg.eigh(Hc)
    qs = [Q(U[:, k]) if abs(U[:, k].sum()) > 1e-9 else np.inf for k in range(3)]
    print(f'V2 trial {trial}: eigenvalues {np.round(w, 4)}  Q of eigenvectors {np.round(qs, 12)}')

# V3: equipartition per degree of freedom: |v_d|^2 = 2 |v_s|^2
vs = s * 1.0; d = np.array([1, -1, 0]) / np.sqrt(2)
v3 = vs + np.sqrt(2) * d
print('V3: per-dof equipartition Q =', Q(v3))

# V4: star graph centre + 2 leaves
star = np.array([[0, 1, 1], [1, 0, 0], [1, 0, 0]], float)
w, U = np.linalg.eigh(star)
print('V4 star eigenvalues', np.round(w, 6), ' centre weight of +sqrt2 mode', np.round(U[0, 2]**2, 6))

# Lepton chiral operator: H = |s><u| + |u><s| with u = doublet direction of the lepton vector
vd = lep - (lep @ s) * s; u = vd / np.linalg.norm(vd)
Hl = np.outer(s, u) + np.outer(u, s)
w, U = np.linalg.eigh(Hl)
for k in range(3):
    x = U[:, k] * np.sign(U[:, k].sum() or 1)
    print(f'  lepton chiral H: lambda={w[k]:+.4f}  eigvec={np.round(x, 5)}  Q={Q(x) if abs(x.sum())>1e-9 else np.inf:.6f}')
cos_lep = (lep @ U[:, 2]) / np.linalg.norm(lep)
print('  |cos(lepton vector, +1 mode)| =', abs(cos_lep))

# V5: partner = -lambda mode; masses ratios with lepton scale a^2
a = lep.mean()
part = U[:, 0] * np.sign(U[:, 0].sum())
mp = (part / part.sum() * 3 * a)**2          # same normalisation sum sqrt m = 3a
print('V5 partner (-1 mode) masses with lepton scale [MeV]:', np.round(np.sort(mp), 2), ' Q =', Q(part))
z = U[:, 1]
print('    zero mode sum sqrt m =', round(z.sum(), 12), ' mass ratios', np.round(np.sort(z**2) / np.sort(z**2)[0], 3))
# missing candidate from record 105: delta_e + pi/3, neutrino r
de = 0.2222248
sq = np.array([1 + np.sqrt(2) * np.cos(de + np.pi/3 + 2*np.pi*k/3) for k in range(3)])
m = np.sort(sq**2)
print('record-105 missing candidate d_e+pi/3: ratios', np.round(m / m[2], 4),
      ' r_NO =', round((m[1]**2 - m[0]**2) / (m[2]**2 - m[0]**2), 4),
      ' r_IO =', round((m[2]**2 - m[1]**2) / (m[2]**2 - m[0]**2), 4), ' (data 0.0294-0.0302)')
print('  partner masses equal d_e+pi/3 triple?', np.allclose(np.sort(mp) / np.sort(mp)[2], m / m[2], atol=1e-6))
