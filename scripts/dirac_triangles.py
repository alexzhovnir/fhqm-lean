"""Record 112: Dirac operator D=[[0,B],[B^dag,0]] on two triangles; |spectrum| as sqrt-masses."""
import numpy as np
P = np.roll(np.eye(3), 1, axis=0)
def Qof(r): return (r**2).sum() / r.sum()**2
def spec(B):
    D = np.block([[np.zeros((3, 3)), B], [B.conj().T, np.zeros((3, 3))]])
    ev = np.sort(np.linalg.eigvalsh(D))
    return ev
def koide_signed(B):
    # signed sqrt-masses: eigenvalues of Hermitian B (if Hermitian), else singular values
    if np.allclose(B, B.conj().T):
        return np.linalg.eigvalsh(B)
    return np.linalg.svd(B, compute_uv=False)
phi = 2/9
for name, s, t, herm in (('D1 t=s', 1, 1, True), ('D3 s^2=2t^2', 1, 1/np.sqrt(2), True),
                         ('D2 one-way t=s', 1, 1, False), ('D2 one-way s^2=2t^2', 1, 1/np.sqrt(2), False)):
    B = s*np.eye(3) + t*np.exp(1j*phi)*P + (t*np.exp(-1j*phi)*P.T if herm else 0)
    r = koide_signed(B)
    print(f'{name:22s} D-spectrum={np.round(spec(B),4)}  sqrt-m={np.round(r,4)}  Q={Qof(r):.6f}')
# D2 general: Q for one-way as function of t/s (phi irrelevant for Q? check)
for ts in (0.5, 1/np.sqrt(2), 1, 2):
    qs = [Qof(np.linalg.svd(np.eye(3) + ts*np.exp(1j*p)*P, compute_uv=False)) for p in (0, 2/9, 1)]
    print(f'one-way t/s={ts:.4f}: Q at phi=0,2/9,1 ->', np.round(qs, 6))
# D3 norms: on-site vs hopping in B
B = np.eye(3) + np.exp(1j*phi)*P/np.sqrt(2) + np.exp(-1j*phi)*P.T/np.sqrt(2)
print('diag norm^2 =', np.sum(abs(np.diag(B))**2), ' offdiag norm^2 =', np.sum(abs(B)**2) - np.sum(abs(np.diag(B))**2))
print('flux through triangle 3*phi =', 3*phi)
