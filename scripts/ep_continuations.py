#!/usr/bin/env python3
"""ep_continuations.py -- record 97: four follow-ups of the 511 keV exceptional point.  numpy only."""
import sys, os
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ep_observables import T_matrix, link

def eps_theta_to_s_u(eps, th):
    s = 1 + 2 * eps
    u = 2 * np.arctan(np.sqrt(s) * np.tan(th / 2))
    return s, u

# ---------------- P3: singular-value ratio along the EP line eps tan(theta/2) = 1
print("P3  singular-value ratio of the block along the line eps*tan(theta/2) = 1 (phi^2 = %.6f)" % ((1 + 5**.5) / 2)**2)
for eps in (0.1, 0.25, 0.5, 1.0, 2.0, 4.0, 10.0):
    th = 2 * np.arctan(1 / eps); s, u = eps_theta_to_s_u(eps, th)
    A, T = link(s, u)
    ev = np.linalg.eigvals(A); sv = np.linalg.svd(T[:2, :2], compute_uv=False)
    print("   eps=%5.2f theta=%6.2f deg  |ev1-ev2|=%.1e  sv ratio=%.6f" % (eps, np.degrees(th), abs(ev[0] - ev[1]), sv[0] / sv[1]))

# ---------------- P4: angle of parallelism
print("P4  u/2 versus the Lobachevsky angle of parallelism Pi(y), tan Pi = 1/sinh y, y = CM rapidity of the electron")
worst = 0
for eps in np.linspace(0.05, 20, 400):
    th = 2 * np.arctan(1 / eps); s, u = eps_theta_to_s_u(eps, th)
    y = np.arcsinh((s - 1) / (2 * np.sqrt(s)))
    Pi = np.arctan(1 / np.sinh(y))
    worst = max(worst, abs(u / 2 - Pi))
print("   max |u/2 - Pi(y)| over 400 points of the line: %.2e" % worst)
s = 3.0; y = np.arcsinh((s - 1) / (2 * np.sqrt(s)))
print("   511 keV: sinh y = %.6f (1/sqrt3 = %.6f), Pi = %.4f deg" % (np.sinh(y), 1 / 3**.5, np.degrees(np.arctan(1 / np.sinh(y)))))
# control: a point off the line
eps, th = 1.0, np.radians(70); s, u = eps_theta_to_s_u(eps, th)
A, _ = link(s, u); ev = np.linalg.eigvals(A)
print("   control (eps=1, theta=70): u/2-Pi = %.4f rad, |ev1-ev2| = %.3f" % (u / 2 - np.arctan(1 / np.sinh(np.arcsinh((s-1)/(2*np.sqrt(s))))), abs(ev[0]-ev[1])))

# ---------------- P1: process tomography with product states only
print("P1  recover R = (A11 - A22)/A21 from probabilities with product (unentangled) states only")
S, U = 3.0, 2 * np.pi / 3
T = T_matrix(S, U)
# full 4x4 in the co-rotating spin frame; basis 0=(up,N) 1=(down,P) 2=(up,P) 3=(down,N)
ph = np.array([np.exp(1j * U / 2), np.exp(-1j * U / 2), np.exp(1j * U / 2), np.exp(-1j * U / 2)])
A4 = np.diag(ph) @ T
# map basis to tensor product (spin x pol): index = 2*spin + pol, spin 0=up, pol 0=N
perm = {0: 0, 1: 3, 2: 1, 3: 2}            # (up,N)->0, (down,P)->3, (up,P)->1, (down,N)->2
P = np.zeros((4, 4)); 
for k, v in perm.items(): P[v, k] = 1
At = P @ A4 @ P.T                           # in the product basis
s_states = [np.array(v, complex) / np.linalg.norm(v) for v in ([1, 0], [0, 1], [1, 1], [1, -1], [1, 1j], [1, -1j])]
states = [np.kron(a, b) for a in s_states for b in s_states]        # 36 product states
rows, probs = [], []
for o in states:
    for i in states:
        # p = |<o|A|i>|^2 = <o| A |i><i| A^dag |o> = vec-linear in X = A (x) conj(A)
        rows.append(np.kron(np.outer(o.conj(), i), np.outer(o.conj(), i).conj()).ravel())
        probs.append(abs(o.conj() @ At @ i)**2)
X, *_ = np.linalg.lstsq(np.array(rows), np.array(probs, complex), rcond=None)
# X = vec of A (x) conj(A) arranged as [ (a b), (c d) ] -> rebuild rank-one matrix
M = X.reshape(4, 4, 4, 4)                     # kron index order: M[f,f',i,i'] = A[f,i] conj(A[f',i'])
G = M.transpose(0, 2, 1, 3).reshape(16, 16)   # G[(f,i),(f',i')] = A[f,i] conj(A[f',i']), rank one
w, V = np.linalg.eigh((G + G.conj().T) / 2)
Arec = (V[:, -1] * np.sqrt(w[-1])).reshape(4, 4)
Arec *= np.exp(-1j * np.angle(Arec[0, 0])) * np.exp(1j * np.angle(At[0, 0]))   # fix the unobservable global phase
print("   reconstruction error (after fixing the global phase): %.1e" % np.abs(Arec - At).max())
B = (P.T @ Arec @ P)[:2, :2]
R = (B[0, 0] - B[1, 1]) / B[1, 0]
print("   R from probabilities = %s  (EP <=> R = +-2)" % np.round(R, 8))
# which observables carry the phase of R: drop transverse spin and 45/circular photon states
keep = [k for k, o in enumerate(states)]
def rank_without(drop_spin_transverse, drop_pol_coh):
    ok = lambda a, b: not ((drop_spin_transverse and a >= 2) or (drop_pol_coh and b >= 2))
    idx = [a * 6 + b for a in range(6) for b in range(6) if ok(a, b)]
    sel = [o_ * 36 + i_ for o_ in idx for i_ in idx]
    return np.linalg.matrix_rank(np.array(rows)[sel], tol=1e-9)
print("   rank of the linear map (need 256 for full tomography): all states %d; no transverse spin %d; no 45/circular photon %d; neither %d"
      % (rank_without(False, False), rank_without(True, False), rank_without(False, True), rank_without(True, True)))
Bl = T[:2, :2]; Rl = (Bl[0, 0] - Bl[1, 1]) / Bl[1, 0]
print("   same R in the fixed lab frame: %s (not +-2)" % np.round(Rl, 6))

# ---------------- P2: PET pairs
print("P2  spin-averaged photon polarisation map at the point, and the PET ratio")
# photon map: rho_gamma -> 1/2 sum_{s,s'} K_{s's} rho K_{s's}^dag with K from At (product basis spin x pol)
K = {(sf, si): At[2*sf:2*sf+2, 2*si:2*si+2] for sf in (0, 1) for si in (0, 1)}
L = sum(np.kron(K[k], K[k].conj()) for k in K) / 2
evL = np.linalg.eigvals(L)
print("   eigenvalues of the 4x4 photon map:", np.round(np.sort_complex(evL), 5))
print("   (the two zeros: 45-deg and circular polarisation are not transferred at 90 deg in the rest frame,")
print("    the Klein-Nishina factor 2 cos(theta) -- true at 90 deg for every energy, not an EP effect)")
for eps in (0.5, 2.0):
    s_, u_ = eps_theta_to_s_u(eps, np.pi / 2)
    T_ = T_matrix(s_, u_); At_ = P @ T_ @ P.T
    K_ = {(sf, si): At_[2*sf:2*sf+2, 2*si:2*si+2] for sf in (0, 1) for si in (0, 1)}
    L_ = sum(np.kron(K_[k], K_[k].conj()) for k in K_) / 2
    print("   control 90 deg, eps=%.1f (off the EP line): eigenvalues" % eps, np.round(np.sort_complex(np.linalg.eigvals(L_)), 5))
Vl = np.linalg.eig(L)[1]; print("   condition number of its eigenvectors: %.2f (finite -> diagonalisable)" % np.linalg.cond(Vl))
th = np.radians(np.linspace(1, 179, 17801)); eps = 1.0
w_ = 1 / (1 + eps * (1 - np.cos(th))); g = w_ + 1 / w_
ratio = 1 + 2 * np.sin(th)**4 / (g**2 - 2 * g * np.sin(th)**2)
k = ratio.argmax(); i90 = np.argmin(abs(th - np.pi / 2))
print("   PET perpendicular/parallel ratio: max %.4f at %.2f deg; at 90 deg %.4f" % (ratio[k], np.degrees(th[k]), ratio[i90]))

# ---------------- record 98: closed form along the line and tangency in the hyperboloid model
print("R98 closed form rho + 1/rho = 2 + 4 e^2 (e^2+1)/((e+1)^2 (e^4+1)) along the line (e = eps)")
worst = 0
for eps in np.linspace(0.05, 20, 300):
    th = 2 * np.arctan(1 / eps); s, u = eps_theta_to_s_u(eps, th)
    sv = np.linalg.svd(T_matrix(s, u)[:2, :2], compute_uv=False); rho = sv[0] / sv[1]
    worst = max(worst, abs(rho + 1 / rho - (2 + 4 * eps**2 * (eps**2 + 1) / ((eps + 1)**2 * (eps**4 + 1)))))
print("   max deviation over 300 points: %.1e" % worst)
print("R98 tangency: distance from the CM point to the geodesic joining the photon ideal points vs electron rapidity y")
def geod_dist(u):
    # hyperboloid model, O = (1,0,0); light-like n1 = (1,1,0), n2 = (1,cos u, sin u); closest point alpha=beta
    n1, n2 = np.array([1, 1, 0.]), np.array([1, np.cos(u), np.sin(u)])
    mink = lambda a, b: a[0] * b[0] - a[1] * b[1] - a[2] * b[2]
    al = 1 / np.sqrt(2 * mink(n1, n2)); x = al * (n1 + n2)
    best = np.arccosh(x[0])
    for t in np.linspace(-3, 3, 2001):               # brute-force check that alpha = beta is the minimum
        a, b = al * np.exp(t), al * np.exp(-t); best = min(best, np.arccosh((a * n1 + b * n2)[0]))
    return np.arccosh(x[0]), best
worst = 0
for eps in np.linspace(0.05, 20, 60):
    th = 2 * np.arctan(1 / eps); s, u = eps_theta_to_s_u(eps, th)
    d, dmin = geod_dist(u); y = np.arccosh((s + 1) / (2 * np.sqrt(s)))
    worst = max(worst, abs(d - y), abs(dmin - d))
print("   max |d - y| on the line (60 points): %.1e" % worst)
d, _ = geod_dist(2 * np.pi / 3)
print("   511 keV: d = %.6f, ln sqrt3 = %.6f (inradius of the ideal triangle)" % (d, np.log(3**.5)))
s, u = eps_theta_to_s_u(1.0, np.radians(70)); d, _ = geod_dist(u)
print("   control eps=1, theta=70: d - y = %.4f" % (d - np.arccosh((s + 1) / (2 * np.sqrt(s)))))
