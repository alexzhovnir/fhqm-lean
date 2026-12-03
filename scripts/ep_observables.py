#!/usr/bin/env python3
"""ep_observables.py -- is the exceptional point of the Compton link operator (s = 3 m^2, u = 120 deg CM,
i.e. a 511 keV photon on an electron at rest scattered by 90 deg) visible in observables?  Record 96.

Same conventions as compton_ring_symbolic.py (Dirac representation, m = 1, CM frame, photon along
(cos a, sin a, 0), polarisations normal = z and in-plane = z x n, spin along z).  numpy only.
Basis: 0 = (up, N), 1 = (down, P), 2 = (up, P), 3 = (down, N); block 1 = (0, 1).
"""
import numpy as np

I2, Z2 = np.eye(2), np.zeros((2, 2))
sx = np.array([[0, 1], [1, 0]], complex); sy = np.array([[0, -1j], [1j, 0]]); sz = np.diag([1, -1]).astype(complex)
g0 = np.block([[I2, Z2], [Z2, -I2]]).astype(complex)
gs = [np.block([[Z2, m], [-m, Z2]]) for m in (sx, sy, sz)]
ID = np.eye(4)


def slash(a):
    return a[0] * g0 - a[1] * gs[0] - a[2] * gs[1] - a[3] * gs[2]


def spinor(p, up):
    chi = np.array([1, 0], complex) if up else np.array([0, 1], complex)
    E = p[0]
    return np.concatenate([np.sqrt(E + 1) * chi, (p[1] * sx + p[2] * sy + p[3] * sz) @ chi / np.sqrt(E + 1)])


BASIS = ((True, 0), (False, 1), (True, 1), (False, 0))


def T_matrix(s, u):
    r = np.sqrt(s); K = (s - 1) / (2 * r); E = (s + 1) / (2 * r)

    def state(a):
        c, sn = np.cos(a), np.sin(a)
        return (np.array([K, K * c, K * sn, 0]), np.array([E, -K * c, -K * sn, 0]),
                (np.array([0, 0, 0, 1.]), np.array([0, -sn, c, 0])))
    k1, p1, pol1 = state(0.0); k2, p2, pol2 = state(u)
    P = p1 + k1; q = p1 - k2
    md = lambda a, b: a[0] * b[0] - a[1:] @ b[1:]
    T = np.zeros((4, 4), complex)
    for f, (upf, jf) in enumerate(BASIS):
        for i, (upi, ji) in enumerate(BASIS):
            e1, e2 = slash(pol1[ji]), slash(pol2[jf])
            ub = spinor(p2, upf).conj() @ g0; u1 = spinor(p1, upi)
            M = e2 @ (slash(P) + ID) @ e1 / (md(P, P) - 1) + e1 @ (slash(q) + ID) @ e2 / (md(q, q) - 1)
            T[f, i] = ub @ M @ u1
    return T


def link(s, u):
    T = T_matrix(s, u)
    return np.diag([np.exp(1j * u / 2), np.exp(-1j * u / 2)]) @ T[:2, :2], T



def main():
    S, U = 3.0, 2 * np.pi / 3
    A, T = link(S, U)
    expect = (1 + 1j) / 2 * np.array([[3, -1], [1, 1]])
    print("check: A(120 deg; s=3) = (1+i)/2 [[3,-1],[1,1]] :", np.allclose(A, expect, atol=1e-12))
    print("check: off-block elements vanish:", np.allclose(T[:2, 2:], 0) and np.allclose(T[2:, :2], 0))
    ev = np.linalg.eigvals(A); print("eigenvalues of A:", np.round(ev, 10))

    # H1 singular values of the block (what |M|^2 sees)
    sv = np.linalg.svd(T[:2, :2], compute_uv=False)
    print("H1 singular values of T_block:", np.round(sv, 6), " ratio", round(sv[0] / sv[1], 6))

    # H2 Klein-Nishina: unpolarised cross-section shape and linear-polarisation asymmetry at 511 keV vs theta
    eps = 1.0
    th = np.radians(np.linspace(1, 179, 17801))
    w = 1 / (1 + eps * (1 - np.cos(th)))                     # omega'/omega
    kn = w**2 * (w + 1 / w - np.sin(th)**2)
    asym = np.sin(th)**2 / (w + 1 / w - np.sin(th)**2)
    print("H2 KN asymmetry max at theta = %.2f deg (value %.4f); at 90 deg: %.4f" %
          (np.degrees(th[asym.argmax()]), asym.max(), asym[np.argmin(abs(th - np.pi / 2))]))
    d_kn = np.gradient(kn, th); i90 = np.argmin(abs(th - np.pi / 2))
    print("H2 d(dsigma/dOmega)/dtheta at 90 deg = %.4f (nonzero -> no extremum)" % d_kn[i90])

    # H3: the degeneracy condition in terms of bilinears. disc = (A11 - A22)^2 + 4 A12 A21.
    def disc(Am):
        return (Am[0, 0] - Am[1, 1])**2 + 4 * Am[0, 1] * Am[1, 0]
    print("H3 discriminant in co-rotating frame:", np.round(disc(A), 12))
    Tb = T[:2, :2]
    print("H3 discriminant of the bare block (no rotation, fixed lab axes):", np.round(disc(Tb), 6))
    # The rotation phase is a relative phase between the two states of the block: measurable only through
    # interference of (up,N) and (down,P), i.e. correlations of transverse electron spin with 45-deg photon polarisation.
    for ang in (0.0, np.pi / 6, np.pi / 3, U / 2, U):
        Ar = np.diag([np.exp(1j * ang / 2), np.exp(-1j * ang / 2)]) @ Tb
        print("   frame turned by %6.1f deg: |disc| = %.6f" % (np.degrees(ang), abs(disc(Ar))))

    # H4 chain
    lam = (1 + 1j); Nn = A / lam - np.eye(2)
    for n in (1, 2, 5, 10):
        An = np.linalg.matrix_power(A / lam, n)
        print("H4 n=%2d: |offdiag of (A/lam0)^n| = %.3f, expected n/2 = %.3f, N^2 = 0: %s" %
              (n, abs(An[0, 1]), n / 2, np.allclose(Nn @ Nn, 0)))
    A2, _ = link(3.0, np.radians(100))
    lam2 = np.linalg.eigvals(A2)
    for n in (1, 5, 10, 20):
        An = np.linalg.matrix_power(A2 / np.sqrt(lam2[0] * lam2[1]), n)
        print("H4 control u=100 deg n=%2d: |offdiag| = %.3f" % (n, abs(An[0, 1])))


if __name__ == "__main__":
    main()
