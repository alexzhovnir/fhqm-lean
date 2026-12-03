"""Record 103: the algebra C[A] of the Compton link as a 2x2x2 tensor.

T1: Cayley hyperdeterminant vs discriminant t^2 - 4d.
T2: tensor class on / off the EP line.
T3: splitting of eigenvalues near the line.
"""
import sympy as sp
import numpy as np
from ep_observables import link as _link


def link(s, u):
    return _link(s, u)[0]


def structure_tensor(t, d):
    T = [[[0, 0], [0, 0]], [[0, 0], [0, 0]]]
    T[0][0] = [1, 0]          # 1*1 = 1
    T[0][1] = [0, 1]          # 1*A = A
    T[1][0] = [0, 1]
    T[1][1] = [-d, t]         # A*A = tA - d
    return T


def hyperdet(a):
    g = lambda i, j, k: a[i][j][k]
    return (g(0,0,0)**2*g(1,1,1)**2 + g(0,0,1)**2*g(1,1,0)**2 + g(0,1,0)**2*g(1,0,1)**2
            + g(1,0,0)**2*g(0,1,1)**2
            - 2*(g(0,0,0)*g(0,0,1)*g(1,1,0)*g(1,1,1) + g(0,0,0)*g(0,1,0)*g(1,0,1)*g(1,1,1)
                 + g(0,0,0)*g(0,1,1)*g(1,0,0)*g(1,1,1) + g(0,0,1)*g(0,1,0)*g(1,0,1)*g(1,1,0)
                 + g(0,0,1)*g(0,1,1)*g(1,1,0)*g(1,0,0) + g(0,1,0)*g(0,1,1)*g(1,0,1)*g(1,0,0))
            + 4*(g(0,0,0)*g(0,1,1)*g(1,0,1)*g(1,1,0) + g(0,0,1)*g(0,1,0)*g(1,0,0)*g(1,1,1)))


t, d = sp.symbols('t d')
H = sp.factor(sp.expand(hyperdet(structure_tensor(t, d))))
print('T1 symbolic: hyperdet =', H, ' ; disc =', sp.expand(t**2 - 4*d))

# sanity: unit tensor <2> has hyperdet 1, W has 0
unit = [[[1, 0], [0, 0]], [[0, 0], [0, 1]]]
W = [[[0, 1], [1, 0]], [[1, 0], [0, 0]]]
print('check: hyperdet(<2>) =', hyperdet(unit), ' hyperdet(W) =', hyperdet(W))


def flat_ranks(T):
    a = np.array(T, dtype=complex)
    return [np.linalg.matrix_rank(a.reshape(2, 4), tol=1e-9),
            np.linalg.matrix_rank(a.transpose(1, 0, 2).reshape(2, 4), tol=1e-9),
            np.linalg.matrix_rank(a.transpose(2, 0, 1).reshape(2, 4), tol=1e-9)]


def on_line_u(s):
    # cos(u/2) = beta, beta = (s-1)/(s+1) (CM electron speed)
    beta = (s - 1) / (s + 1)
    return 2 * np.arccos(beta)


print('\nT2/T3 numeric along s; u = EP angle * (1+x)')
for s in [1.5, 3.0, 6.0]:
    u0 = on_line_u(s)
    for x in [0.0, 1e-2, 1e-4]:
        A = link(s, u0 * (1 + x))
        tr, de = np.trace(A), np.linalg.det(A)
        T = structure_tensor(tr, de)
        ev = np.linalg.eigvals(A)
        mult_one = np.linalg.norm(A - tr / 2 * np.eye(2))
        print(f's={s:4} x={x:7.0e} |hyperdet|={abs(hyperdet(T)):.3e} |disc|={abs(tr**2-4*de):.3e} '
              f'split={abs(ev[0]-ev[1]):.3e} flat={flat_ranks(T)} |A-t/2|={mult_one:.2f}')

# T3 scaling exponent
s = 3.0; u0 = on_line_u(s)
xs = np.array([1e-3, 1e-4, 1e-5])
sp_ = [abs(np.subtract(*np.linalg.eigvals(link(s, u0 * (1 + x))))) for x in xs]
print('\nT3 slope log(split)/log(x):', np.polyfit(np.log(xs), np.log(sp_), 1)[0])

# T5: Brannen circulant is normal
a, c, dl = 1.0, np.sqrt(2), 2 / 9
P = np.roll(np.eye(3), 1, axis=0)
R = a * (np.eye(3) + c / 2 * (np.exp(1j * dl) * P + np.exp(-1j * dl) * P.T))
print('T5: ||R R^H - R^H R|| =', np.linalg.norm(R @ R.conj().T - R.conj().T @ R),
      ' eigenvalues', np.round(np.sort(np.linalg.eigvals(R).real), 5))
