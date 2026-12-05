#!/usr/bin/env python3
"""ep_jacob_wick.py -- record 100: the tree-level Compton map gamma e -> gamma e in the Jacob-Wick helicity basis
(the convention of Blasone et al., arXiv:2604.10136: D(phi, theta, -phi) with phi = 0, outgoing states labelled by the
same helicities).  Particle a = photon (along +z), particle b = electron (along -z, Jacob-Wick second-particle state).
Scattering in the x-z plane by the CM angle theta.  Dirac representation, m = 1.  numpy only."""
import numpy as np

I2, Z2 = np.eye(2), np.zeros((2, 2))
sx = np.array([[0, 1], [1, 0]], complex); sy = np.array([[0, -1j], [1j, 0]]); sz = np.diag([1, -1]).astype(complex)
g0 = np.block([[I2, Z2], [Z2, -I2]]).astype(complex)
gs = [np.block([[Z2, m], [-m, Z2]]) for m in (sx, sy, sz)]
ID = np.eye(4)
Sy = np.block([[sy, Z2], [Z2, sy]])                   # Sigma_y


def slash(a):
    return a[0] * g0 - a[1] * gs[0] - a[2] * gs[1] - a[3] * gs[2]


def md(a, b):
    return a[0] * b[0] - a[1:] @ b[1:]


def Ry(t):
    c, s = np.cos(t), np.sin(t)
    return np.array([[c, 0, s], [0, 1, 0], [-s, 0, c]])


def spin_rot(t):                                      # Dirac-spinor rotation about y by angle t
    return np.cos(t / 2) * np.eye(4) - 1j * np.sin(t / 2) * Sy      # exp(-i t Sigma_y / 2), Sigma_y^2 = 1


def matrix(s, th):
    r = np.sqrt(s); K = (s - 1) / (2 * r); E = (s + 1) / (2 * r)
    ka = np.array([K, 0, 0, K]); pb = np.array([E, 0, 0, -K])
    R = Ry(th)
    kc = np.concatenate([[K], R @ ka[1:]]); pd = np.concatenate([[E], R @ pb[1:]])
    eps = {+1: -np.array([1, 1j, 0]) / np.sqrt(2), -1: np.array([1, -1j, 0]) / np.sqrt(2)}
    def ephot(l, rot):
        return np.concatenate([[0], rot @ eps[l]])
    def u_plusz(l):                                   # electron along +z with helicity l = +-1/2
        chi = np.array([1, 0], complex) if l > 0 else np.array([0, 1], complex)
        return np.concatenate([np.sqrt(E + 1) * chi, (2 * l) * K * chi / np.sqrt(E + 1)])
    def u_b(l, t):                                    # Jacob-Wick particle b: (-1)^(s-l) e^{-i pi J_y}, then rotation by t
        return spin_rot(t) @ ((-1) ** (0.5 - l) * spin_rot(np.pi) @ u_plusz(l))
    hel = [(+1, +0.5), (+1, -0.5), (-1, +0.5), (-1, -0.5)]   # |RR>, |RL>, |LR>, |LL>  (photon, electron)
    M = np.zeros((4, 4), complex)
    for f, (lc, ld) in enumerate(hel):
        for i, (la, lb) in enumerate(hel):
            ea, ec = slash(ephot(la, np.eye(3))), slash(np.conj(ephot(lc, R)))
            ub, ud = u_b(lb, 0.0), u_b(ld, th)
            assert np.allclose((slash(pb) - ID) @ ub, 0) and np.allclose((slash(pd) - ID) @ ud, 0)
            P, q = pb + ka, pb - kc
            amp = ec @ (slash(P) + ID) @ ea / (md(P, P) - 1) + ea @ (slash(q) + ID) @ ec / (md(q, q) - 1)
            M[f, i] = (np.conj(ud) @ g0) @ amp @ ub
    return M


def defect(M, tol=1e-7):
    ev = np.linalg.eigvals(M)
    out = []
    for lam in ev:
        geo = 4 - np.linalg.matrix_rank(M - lam * np.eye(4), tol=tol)
        alg = int(np.sum(abs(ev - lam) < 1e-5))
        out.append((np.round(lam, 6), alg, geo))
    return sorted(set(out), key=lambda x: (x[0].real, x[0].imag))


if __name__ == "__main__":
    M = matrix(3.0, 2 * np.pi / 3)
    np.set_printoptions(precision=5, suppress=True, linewidth=140)
    print("M (Jacob-Wick helicity basis RR, RL, LR, LL) at s = 3, theta_CM = 120 deg:\n", M)
    ph = M[np.unravel_index(np.argmax(abs(M)), M.shape)]; Mr = M / (ph / abs(ph))
    print("real after removing one global phase:", np.allclose(Mr.imag, 0, atol=1e-10), " max |Im| =", abs(Mr.imag).max())
    print("eigenvalues (value, algebraic, geometric multiplicity):", defect(M))
    Mn = M / np.sqrt(abs(np.linalg.det(M)))**0.5
    for lam in sorted(set(np.round(np.linalg.eigvals(M), 6)), key=lambda z: (z.real, z.imag)):
        N = M - lam * np.eye(4)
        print("  lam =", lam, " rank(M - lam) =", np.linalg.matrix_rank(N, tol=1e-7), " rank((M - lam)^2) =", np.linalg.matrix_rank(N @ N, tol=1e-7))
    # parity pattern of their eq. (51): rows (A B C D; H E F -I; I F E -H; D -C -B A)
    A_, B_, C_, D_ = M[0]; H_, E_, F_ = M[1, 0], M[1, 1], M[1, 2]; I_ = M[2, 0]
    pat = np.array([[A_, B_, C_, D_], [H_, E_, F_, -I_], [I_, F_, E_, -H_], [D_, -C_, -B_, A_]])
    print("matches the parity pattern of their eq. (51):", np.allclose(M, pat, atol=1e-10))
    print("control off the line (s = 3, theta = 100 deg):", defect(matrix(3.0, np.radians(100))))
    worst = 0
    for mu in (0.2, 0.5, 1 / np.sqrt(3), 1.0, 2.0, 5.0):
        s = (mu + np.sqrt(mu * mu + 1))**2; th = 2 * np.arctan(1 / mu)
        d = defect(matrix(s, th)); print("  on the line mu = %.4f theta = %.2f deg:" % (mu, np.degrees(th)), d)
