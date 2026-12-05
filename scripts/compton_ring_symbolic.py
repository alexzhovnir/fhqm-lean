#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
compton_ring_symbolic.py -- the planar Compton "symbol" derived by exact computer algebra (Dirac representation).

Exact counterpart of sections BJ - BQ of koide_bridges.py (which are double-precision numerics): every closed form
quoted in docs/AMPLITUDE_RING_EN.md for the planar ring is checked here as an identity.  Written during the
independent audit of December 2026 by a reviewer who did not use the project's code, then read and adopted.
A second derivation in a different representation (Weyl matrices, helicity states) agreed with it.

Self-contained: needs only Python 3 and sympy.  Nothing is imported from the project.
Every check prints ONE line that ends in OK or FAIL; lines starting with '#' are comments.
Exit status 0 iff no check failed.

Conventions (units m = 1, amplitude M = -e^2 T):
  T = ubar(p2) [ G2 (Pslash + 1) G1/(s - 1) + G1 (qslash + 1) G2/(u_M - 1) ] u(p1),
  G1 = eps1slash - (kappa/2) eps1slash k1slash   (absorbed photon),
  G2 = eps2slash + (kappa/2) eps2slash k2slash   (emitted photon),
  P = p1 + k1, q = p1 - k2, u_M = q^2;  Dirac representation;
  u(p, chi) = ( sqrt(E+1) chi , (sigma.p) chi / sqrt(E+1) ), chi = spin up / down along z;
  centre-of-mass frame, photon along n = (cos a, sin a, 0) with momentum K n, electron -K n,
  K = (s-1)/(2 sqrt s), E = (s+1)/(2 sqrt s); polarisations: normal = z, in-plane = z x n.
  Basis order: 0 = (up, normal), 1 = (down, in-plane), 2 = (up, in-plane), 3 = (down, normal); block 1 = (0, 1).
  Link operator A(u) = diag(e^{+iu/2}, e^{-iu/2}) T_block1(0 -> u);  symbol t = Tr A / 2.

Variables: r = sqrt(s) > 1, c2 = cos(u/2), s2 = sin(u/2) with c2^2 + s2^2 = 1, kappa.
How identities are proved: both sides are rational functions of (r, c2, s2, kappa) over Q(i) (or Q(i, sqrt3)).
The difference is brought to one fraction and its numerator is reduced modulo c2^2 + s2^2 - 1 to the unique
normal form of degree <= 1 in s2; the identity holds on the whole circle iff that normal form is the zero
polynomial.  (Section 9 repeats three main identities with the rational parametrisation by tan(u/4), and
section 10 re-evaluates the amplitude from the literal definitions at exact rational points.)

Sections: 0 Dirac algebra, kinematics, spinors, Pauli vertex;  1 the matrix T(0 -> u; kappa);  2 the four elements
of A(u) at kappa = 0;  3 K0;  4 K2;  5 K3;  6 K4 (and the Klein-Nishina sum);  7 Pauli term, t(u; s, kappa), H3
(and Powell's sum);  8 the special point, K6, the ring of three;  9 second route (tan(u/4));  10 exact rational
points from the literal definitions;  11 rotation covariance;  12 the 12 x 12 matrix of the triangle built
directly (means over symmetry types, K1);  13 negative controls (wrong statements must be rejected).
Run time: about one minute.
"""
import sys
import time
import sympy as sp
from sympy import I, Rational, sqrt, Matrix, eye

T_START = time.time()
COUNT = {"OK": 0, "FAIL": 0}


def report(label, ok):
    ok = bool(ok)
    COUNT["OK" if ok else "FAIL"] += 1
    print(f"{label} : {'OK' if ok else 'FAIL'}")
    sys.stdout.flush()


def note(text):
    print("# " + text)
    sys.stdout.flush()


# ----------------------------------------------------------------------------------------------------------
# symbols and the exact zero test
# ----------------------------------------------------------------------------------------------------------
r = sp.Symbol('r', positive=True)          # r = sqrt(s)
c2 = sp.Symbol('c2', real=True)            # cos(u/2)
s2 = sp.Symbol('s2', real=True)            # sin(u/2)
kap = sp.Symbol('kappa', real=True)        # anomalous moment
s = r**2


def red(expr):
    """Normal form of a polynomial modulo c2^2 + s2^2 - 1 (s2^2 -> 1 - c2^2): degree <= 1 in s2, expanded."""
    p = sp.Poly(sp.expand(expr), s2)
    out = 0
    for (n,), co in p.terms():
        out += co * (1 - c2**2) ** (n // 2) * s2 ** (n % 2)
    return sp.expand(out)


def iszero(expr):
    """Exact test 'expr == 0 on the circle c2^2 + s2^2 = 1' for a rational expression."""
    n, d = sp.fraction(sp.together(expr))
    if red(d) == 0:
        raise ZeroDivisionError("denominator vanishes identically")
    return red(n) == 0


def mat_iszero(M):
    return all(iszero(x) for x in M)


def conj(expr):
    """Complex conjugate of an expression in real symbols (and real radicals): i -> -i."""
    return sp.sympify(expr).subs(I, -I)


def re_im(expr):
    """Real and imaginary parts of a rational expression with a real denominator (real symbols)."""
    n, d = sp.fraction(sp.together(expr))
    n, d = sp.expand(n), sp.expand(d)
    assert not d.has(I)
    re_, im_ = n.coeff(I, 0), n.coeff(I, 1)
    assert sp.expand(re_ + I * im_ - n) == 0
    return re_ / d, im_ / d


# ----------------------------------------------------------------------------------------------------------
# 0. Dirac algebra, kinematics, spinors
# ----------------------------------------------------------------------------------------------------------
sx = Matrix([[0, 1], [1, 0]])
sy = Matrix([[0, -I], [I, 0]])
sz = Matrix([[1, 0], [0, -1]])
I2, Z2, ID = eye(2), sp.zeros(2, 2), eye(4)


def blk(a, b, c, d):
    return a.row_join(b).col_join(c.row_join(d))


g0 = blk(I2, Z2, Z2, -I2)
gs = [blk(Z2, m, -m, Z2) for m in (sx, sy, sz)]
gam = [g0] + gs
eta = sp.diag(1, -1, -1, -1)


def slash(a):
    return a[0] * g0 - a[1] * gs[0] - a[2] * gs[1] - a[3] * gs[2]


def mdot(a, b):
    return a[0] * b[0] - a[1] * b[1] - a[2] * b[2] - a[3] * b[3]


report("0.1 Clifford algebra {gamma_mu, gamma_nu} = 2 eta_mu_nu, gamma_0 Hermitian, gamma_i anti-Hermitian",
       all(gam[m] * gam[n] + gam[n] * gam[m] == 2 * eta[m, n] * ID for m in range(4) for n in range(4))
       and g0.H == g0 and all(g.H == -g for g in gs))

K = (r**2 - 1) / (2 * r)          # momentum in the centre-of-mass frame
E = (r**2 + 1) / (2 * r)          # electron energy


def state(cosa, sina):
    """Photon along (cosa, sina, 0), electron opposite; polarisations (normal, in-plane = z x n)."""
    k = (K, K * cosa, K * sina, 0)
    p = (E, -K * cosa, -K * sina, 0)
    return k, p, ((0, 0, 0, 1), (0, -sina, cosa, 0))


def spinor_scaled(p, up):
    """sqrt(2 r) u(p, chi).  With sqrt(E+1) = (r+1)/sqrt(2r) [checked in 0.3]:
       u = ( sqrt(E+1) chi, (sigma.p) chi/sqrt(E+1) )  =>  sqrt(2r) u = ( (r+1) chi, 2 r (sigma.p) chi/(r+1) )."""
    chi = Matrix([1, 0]) if up else Matrix([0, 1])
    low = ((p[1] * sx + p[2] * sy + p[3] * sz) * chi * (2 * r / (r + 1))).applyfunc(sp.cancel)
    return ((r + 1) * chi).col_join(low)


BASIS = ((True, 0), (False, 1), (True, 1), (False, 0))     # (spin up?, polarisation index)
cu, su = c2**2 - s2**2, 2 * s2 * c2                         # cos u, sin u
k1, p1, pol1 = state(1, 0)
k2, p2, pol2 = state(cu, su)
P = tuple(x + y for x, y in zip(p1, k1))
q = tuple(x - y for x, y in zip(p1, k2))
kin = [mdot(k1, k1), mdot(k2, k2), mdot(p1, p1) - 1, mdot(p2, p2) - 1, mdot(P, P) - s]
kin += [mdot(e_, k_) for e_, k_ in ((pol1[0], k1), (pol1[1], k1), (pol2[0], k2), (pol2[1], k2))]
kin += [mdot(e_, e_) + 1 for e_ in pol1 + pol2] + [mdot(pol1[0], pol1[1]), mdot(pol2[0], pol2[1])]
kin += [tuple(a + b - c - d for a, b, c, d in zip(p1, k1, p2, k2))[i] for i in range(4)]
report("0.2 kinematics: k^2 = 0, p^2 = 1, P^2 = s, eps.k = 0, eps^2 = -1, eps_N.eps_P = 0, p1 + k1 = p2 + k2",
       all(iszero(x) for x in kin))
report("0.3 spinor normalisation factor: ((r+1)/sqrt(2r))^2 = E + 1, i.e. (r+1)^2 = 2 r (E+1)",
       sp.cancel((r + 1)**2 - 2 * r * (E + 1)) == 0)
sp_ok = True
for (pp, cs_) in ((p1, None), (p2, None)):
    for up in (True, False):
        u_ = spinor_scaled(pp, up)
        sp_ok &= mat_iszero((slash(pp) - ID) * u_)                               # Dirac equation
        sp_ok &= iszero((u_.H * g0 * u_)[0, 0] / (2 * r) - 2)                      # ubar u = 2
    sp_ok &= iszero((spinor_scaled(pp, True).H * g0 * spinor_scaled(pp, False))[0, 0])
report("0.4 spinors: (pslash - 1) u = 0, ubar u = 2, ubar(up) u(down) = 0 (both momenta)", sp_ok)
den_s = sp.cancel(mdot(P, P) - 1)
den_u = sp.cancel(mdot(q, q) - 1)
tM = mdot(tuple(x - y for x, y in zip(k1, k2)), tuple(x - y for x, y in zip(k1, k2)))
D = r**2 * c2**2 + s2**2                   # = s cos^2(u/2) + sin^2(u/2) = ((s+1) + (s-1) cos u)/2
Dn = 1 + (r**2 - 1) * c2**2                # its normal form
report("0.5 denominators: s - 1 = r^2 - 1;  u_M - 1 = -(s-1)(s c2^2 + s2^2)/s;  s + t + u_M = 2;  2 D = (s+1) + (s-1) cos u",
       sp.expand(den_s - (r**2 - 1)) == 0 and iszero(den_u + (s - 1) * D / s)
       and iszero(mdot(P, P) + tM + mdot(q, q) - 2) and iszero(2 * D - ((s + 1) + (s - 1) * cu)) and red(D - Dn) == 0)

# the Pauli vertex in standard form (this is what fixes the meaning and the sign of kappa)
sig_mn = [[I / 2 * (gam[m] * gam[n] - gam[n] * gam[m]) for n in range(4)] for m in range(4)]      # sigma^{mu nu}
LOW = (1, -1, -1, -1)


def sig_contract(a, b):
    """a_mu sigma^{mu nu} b_nu for contravariant components a, b."""
    out = sp.zeros(4, 4)
    for m in range(4):
        for n in range(4):
            out += (LOW[m] * a[m]) * sig_mn[m][n] * (LOW[n] * b[n])
    return out


av, bv = sp.symbols('a0:4', real=True), sp.symbols('b0:4', real=True)
id_slash = (slash(av) * slash(bv) - mdot(av, bv) * ID + I * sig_contract(av, bv)).applyfunc(sp.expand) == sp.zeros(4, 4)
id_gordon = True
for m in range(4):
    lhs = gam[m] * slash(av) + slash(bv) * gam[m]
    rhs = (av[m] + bv[m]) * ID
    for n in range(4):
        rhs += I * sig_mn[m][n] * LOW[n] * (bv[n] - av[n])
    id_gordon &= (lhs - rhs).applyfunc(sp.expand) == sp.zeros(4, 4)
shell_pts = [(Rational(5, 4), Rational(3, 4), 0, 0), (Rational(3, 2), Rational(1, 2), 1, 0), (3, 2, 0, 2),
             (Rational(9, 4), 1, Rational(7, 4), 0), (Rational(3, 2), 1, 0, Rational(1, 2)), (3, 0, -2, 2)]


def spinor_unnorm(p, up):
    """(E + 1) chi, (sigma.p) chi: a multiple of u(p, chi)."""
    chi = Matrix([1, 0]) if up else Matrix([0, 1])
    return ((p[0] + 1) * chi).col_join((p[1] * sx + p[2] * sy + p[3] * sz) * chi)


gordon_pts, n_pairs = all(mdot(p_, p_) == 1 for p_ in shell_pts), 0
for ia, pa_ in enumerate(shell_pts):
    for ib, pb_ in enumerate(shell_pts):
        if ia == ib:
            continue
        n_pairs += 1
        qv_ = tuple(y - x for x, y in zip(pa_, pb_))                  # q = p' - p
        for upa in (True, False):
            for upb in (True, False):
                ua, ubar_b = spinor_unnorm(pa_, upa), spinor_unnorm(pb_, upb).H * g0
                for m in range(4):
                    sq_ = sp.zeros(4, 4)
                    for n in range(4):
                        sq_ += sig_mn[m][n] * LOW[n] * qv_[n]
                    full = (ubar_b * (gam[m] + I * kap / 2 * sq_) * ua)[0, 0]
                    gord = (ubar_b * ((pa_[m] + pb_[m]) / 2 * ID + (1 + kap) * I / 2 * sq_) * ua)[0, 0]
                    gordon_pts &= sp.expand(full - gord) == 0
report("0.6 Pauli vertex in standard form: aslash bslash = a.b - i a_mu sigma^{mu nu} b_nu, so for eps.k = 0: eps-slash -+ (kappa/2) eps-slash k-slash = eps_mu [gamma^mu + (i kappa/2) sigma^{mu nu} q_nu] with q = +k (absorbed), -k (emitted); Gordon identity gamma^mu pslash + p'slash gamma^mu = (p+p')^mu + i sigma^{mu nu} (p'-p)_nu",
       id_slash and id_gordon)
report(f"0.7 on shell (exact, {n_pairs} pairs of rational momenta, all spins and mu): ubar' [gamma^mu + (i kappa/2) sigma^{{mu nu}} q_nu] u = ubar' [(p+p')^mu/2 + (1 + kappa)(i/2) sigma^{{mu nu}} q_nu] u : the magnetic coupling is (1 + kappa) times Dirac's, g/2 = 1 + kappa",
       gordon_pts)

# ----------------------------------------------------------------------------------------------------------
# 1. the matrix T(0 -> u; kappa), all sixteen elements
# ----------------------------------------------------------------------------------------------------------
sP, sq = slash(P) + ID, slash(q) + ID


def amp_num(vec_in, vec_out, upi, upf):
    """Numerator of one amplitude over DEN = 2 r (r^2 - 1) D, for the 'polarisation' four-vectors vec_in, vec_out."""
    e1, e2 = slash(vec_in), slash(vec_out)
    V1 = e1 - kap / 2 * e1 * slash(k1)          # absorbed photon
    V2 = e2 + kap / 2 * e2 * slash(k2)          # emitted photon
    ub = spinor_scaled(p2, upf).H * g0
    u1 = spinor_scaled(p1, upi)
    Ns = sp.expand((ub * (V2 * sP * V1) * u1)[0, 0])
    Nu = sp.expand((ub * (V1 * sq * V2) * u1)[0, 0])
    # T = (Ns/(s-1) + Nu/(u_M-1))/(2r) = (Ns D - Nu r^2) / (2 r (r^2-1) D)        [by 0.3 and 0.5]
    return red(Ns * Dn - Nu * r**2)


Num = sp.zeros(4, 4)
for f, (upf, jf) in enumerate(BASIS):
    for i, (upi, ji) in enumerate(BASIS):
        Num[f, i] = amp_num(pol1[ji], pol2[jf], upi, upf)
DEN = 2 * r * (r**2 - 1) * Dn
T = Num / DEN
note(f"T(0 -> u; kappa) built: {time.time() - T_START:.1f} s")
gauge_in = all(amp_num(k1, pol2[jf], upi, upf) == 0 for jf in (0, 1) for upi in (True, False) for upf in (True, False))
gauge_out = all(amp_num(pol1[ji], k2, upi, upf) == 0 for ji in (0, 1) for upi in (True, False) for upf in (True, False))
report("1.0 gauge invariance: replacing the polarisation vector of the absorbed photon by k1, or of the emitted photon by k2, gives zero for all spins and the other polarisation, any kappa",
       gauge_in and gauge_out)
report("1.1 reflection in the plane: the eight elements between the blocks (0,1) and (2,3) vanish identically (any kappa)",
       all(Num[f, i] == 0 for f in range(4) for i in range(4) if (f < 2) != (i < 2)))
report("1.2 block 2 is the mirror image of block 1: T33 = conj T00, T22 = conj T11, T32 = -conj T01, T23 = -conj T10 (any kappa)",
       iszero(T[3, 3] - conj(T[0, 0])) and iszero(T[2, 2] - conj(T[1, 1]))
       and iszero(T[3, 2] + conj(T[0, 1])) and iszero(T[2, 3] + conj(T[1, 0])))
report("1.3 T is a polynomial of degree 2 in kappa (two vertices)",
       all(sp.Poly(Num[f, i], kap).degree() <= 2 for f in range(4) for i in range(4) if Num[f, i] != 0))

ep, em = c2 + I * s2, c2 - I * s2          # e^{+iu/2}, e^{-iu/2}
A = Matrix([[ep * T[0, 0], ep * T[0, 1]], [em * T[1, 0], em * T[1, 1]]])      # link operator, any kappa
A0 = A.subs(kap, 0)
t_k = (A[0, 0] + A[1, 1]) / 2              # symbol, any kappa
t_0 = t_k.subs(kap, 0)

# ----------------------------------------------------------------------------------------------------------
# 2. closed forms of the four elements of A(u) at kappa = 0
# ----------------------------------------------------------------------------------------------------------
zp, zm = r * c2 + I * s2, r * c2 - I * s2
A11_0 = zp * (D + r**2) / (r * D)
A22_0 = ((s - 1) * s2**2 * zp + 2 * (r**2 * c2**2 - s2**2) * zm) / (r * D)
A21_0 = I * (s - 1) * s2**2 * zm / (r * D)
A12_0 = -A21_0
report("2.1 A11(u) = (r c2 + i s2)(D + s)/(r D),  D = s c2^2 + s2^2", iszero(A0[0, 0] - A11_0))
report("2.2 A22(u) = [ (s-1) s2^2 (r c2 + i s2) + 2 (s c2^2 - s2^2)(r c2 - i s2) ]/(r D)", iszero(A0[1, 1] - A22_0))
report("2.3 A21(u) = +i (s-1) s2^2 (r c2 - i s2)/(r D)", iszero(A0[1, 0] - A21_0))
report("2.4 A12(u) = -i (s-1) s2^2 (r c2 - i s2)/(r D) = -A21(u)", iszero(A0[0, 1] - A12_0))

# rest-frame variables: tan(theta/2) = tan(u/2)/sqrt(s), w = 1 + ((s-1)/2)(1 - cos theta)
Th = s2 / (r * c2)
cth = (1 - Th**2) / (1 + Th**2)
sth = 2 * Th / (1 + Th**2)
eps = (s - 1) / 2
w = 1 + eps * (1 - cth)
Zp, Zm = r * zp / D, r * zm / D            # claimed: sqrt(w) e^{+i theta/2}, sqrt(w) e^{-i theta/2}
report("2.5 rest-frame variables: cos(theta) = (s c2^2 - s2^2)/D, sin(theta) = 2 r c2 s2/D, w = s/D, w - 1 = (s-1) s2^2/D >= 0",
       iszero(cth - (r**2 * c2**2 - s2**2) / D) and iszero(sth - 2 * r * c2 * s2 / D) and iszero(w - s / D)
       and iszero(w - 1 - (s - 1) * s2**2 / D))


def boost(a):
    """Lorentz boost to the rest frame of the initial electron (velocity -K/E along x, gamma = E)."""
    return (E * a[0] + K * a[1], E * a[1] + K * a[0], a[2], a[3])


p1b, k1b, k2b = boost(p1), boost(k1), boost(k2)
report("2.5b the same variables from an explicit boost to the rest frame of the initial electron: p1' = (1, 0, 0, 0), omega = (s-1)/2, cos(theta) = k2'_x/omega', sin(theta) = k2'_y/omega', w = omega/omega'",
       sp.cancel(E**2 - K**2 - 1) == 0 and all(iszero(x) for x in (p1b[0] - 1, p1b[1], p1b[2], k1b[0] - eps, k1b[1] - eps, k1b[2],
                                                                    mdot(k2b, k2b), k2b[1] / k2b[0] - cth, k2b[2] / k2b[0] - sth, k1b[0] / k2b[0] - w)))
reZ, imZ = re_im(Zp)
report("2.6 Z = r (r c2 + i s2)/D is sqrt(w) e^{i theta/2}: Z conj(Z) = w, Z^2 = w e^{i theta}, Im Z/Re Z = tan(theta/2), Re Z = s c2/D (sign of cos(u/2)), Z(u=0) = 1",
       iszero(Zp * Zm - w) and iszero(Zp**2 - w * (cth + I * sth)) and iszero(imZ / reZ - Th) and iszero(reZ - s * c2 / D)
       and sp.simplify(Zp.subs({c2: 1, s2: 0}) - 1) == 0)
report("2.7 A11 = (sqrt w + 1/sqrt w) e^{i theta/2}  [as (1 + 1/w) Z]", iszero(A0[0, 0] - (1 + 1 / w) * Zp))
report("2.8 A22 = (sqrt w - 1/sqrt w) e^{i theta/2} + (2 cos theta/sqrt w) e^{-i theta/2}  [as (1 - 1/w) Z + (2 cos theta/w) conj Z]",
       iszero(A0[1, 1] - ((1 - 1 / w) * Zp + 2 * cth / w * Zm)))
report("2.9 A21 = -A12 = i (sqrt w - 1/sqrt w) e^{-i theta/2}  [as i (1 - 1/w) conj Z]",
       iszero(A0[1, 0] - I * (1 - 1 / w) * Zm) and iszero(A0[0, 1] + I * (1 - 1 / w) * Zm))

# ----------------------------------------------------------------------------------------------------------
# 3. K0: the forward amplitude
# ----------------------------------------------------------------------------------------------------------
fwd = {c2: 1, s2: 0}
Tf = T.subs(fwd)
report("3.1 K0: T(0 -> 0) = 2 x identity (all sixteen elements) at kappa = 0, every s",
       all(sp.cancel(x) == 0 for x in (Tf.subs(kap, 0) - 2 * ID)))

# ----------------------------------------------------------------------------------------------------------
# 4. K2: the closed form of the symbol
# ----------------------------------------------------------------------------------------------------------
t_K2 = (c2 * ((3 * s - 1) + (s + 1) * cu) + 2 * I * (s + 1) * s2**3 / r) / ((s + 1) + (s - 1) * cu)
report("4.1 K2: t = { cos(u/2)[(3s-1) + (s+1) cos u] + i 2(s+1) sin^3(u/2)/sqrt(s) } / [(s+1) + (s-1) cos u]", iszero(t_0 - t_K2))
ret0, imt0 = re_im(t_0)
report("4.2 K2: Re t - 2 cos(u/2) = (s - 3) cos(u/2) sin^2(u/2)/(s cos^2(u/2) + sin^2(u/2))  => zero for all u iff s = 3",
       iszero(ret0 - 2 * c2 - (s - 3) * c2 * s2**2 / D))
report("4.3 Im t = (s+1) sin^3(u/2)/(sqrt(s) (s cos^2(u/2) + sin^2(u/2)))", iszero(imt0 - (s + 1) * s2**3 / (r * D)))
report("4.4 rest-frame form: t = sqrt(w) e^{i theta/2} + (cos theta/sqrt w) e^{-i theta/2}  [as Z + (cos theta/w) conj Z]",
       iszero(t_0 - (Zp + cth / w * Zm)))
report("4.5 t(-u) = conj t(u), t(u + 2 pi) = -t(u); A(-u) = A(u)^dagger, A(u + 2 pi) = -A(u)  (kappa = 0)",
       iszero(t_0.subs(s2, -s2) - conj(t_0)) and iszero(t_0.subs({c2: -c2, s2: -s2}, simultaneous=True) + t_0)
       and mat_iszero(A0.subs(s2, -s2) - A0.applyfunc(conj).T) and mat_iszero(A0.subs({c2: -c2, s2: -s2}, simultaneous=True) + A0))
report("4.6 Thomson limit s -> 1: t -> 2 (cos^3(u/2) + i sin^3(u/2))", iszero(t_K2.subs(r, 1) - 2 * (c2**3 + I * s2**3)))
# a right angle in the rest frame: tan(u/2) = sqrt(s), i.e. (c2, s2) = (1, r)/sqrt(1 + s); then t^2 = i (1 + eps), Re t > 0
t_right = t_K2.subs({c2: 1 / sqrt(1 + r**2), s2: r / sqrt(1 + r**2)}, simultaneous=True)
report("4.7 right angle in the rest frame (tan(u/2) = sqrt s): t = sqrt(1 + eps) e^{i pi/4}  [t = (1+i) sqrt((s+1)/4)]",
       sp.simplify(t_right - (1 + I) * sqrt(1 + r**2) / 2) == 0)

# ----------------------------------------------------------------------------------------------------------
# 5. K3: u = 120 degrees
# ----------------------------------------------------------------------------------------------------------
u120 = {c2: Rational(1, 2), s2: sqrt(3) / 2}
ret120, imt120 = re_im(t_0.subs(u120))
report("5.1 K3: Re t(120 deg) = (5s - 3)/(2(s + 3))", sp.cancel(sp.together(ret120 - (5 * s - 3) / (2 * (s + 3)))) == 0)
report("5.2 K3: Im t(120 deg) = 3 sqrt3 (s + 1)/(2 sqrt(s) (s + 3))",
       sp.expand(sp.fraction(sp.together(imt120 - 3 * sqrt(3) * (s + 1) / (2 * r * (s + 3))))[0]) == 0)
report("5.3 corollaries: Re t(120) - 1 = 3(s - 3)/(2(s + 3));  |t(120)|^2 - 2 = (s - 3)(17 s^2 - 9)/(4 s (s + 3)^2)",
       sp.cancel(sp.together(ret120 - 1 - 3 * (s - 3) / (2 * (s + 3)))) == 0
       and sp.expand(sp.fraction(sp.together(ret120**2 + imt120**2 - 2 - (s - 3) * (17 * s**2 - 9) / (4 * s * (s + 3)**2)))[0]) == 0)

# ----------------------------------------------------------------------------------------------------------
# 6. K4: discriminant and off-diagonal elements
# ----------------------------------------------------------------------------------------------------------
disc0 = (A0[0, 0] + A0[1, 1])**2 - 4 * (A0[0, 0] * A0[1, 1] - A0[0, 1] * A0[1, 0])
report("6.1 K4: (Tr A)^2 - 4 det A = (4/w) ((w-1)^2 - sin^2 theta) e^{-i theta}",
       iszero(disc0 - 4 / w * ((w - 1)**2 - sth**2) * (cth - I * sth)))
report("6.2 A12 A21 = ((w-1)^2/w) e^{-i theta}", iszero(A0[0, 1] * A0[1, 0] - (w - 1)**2 / w * (cth - I * sth)))
m12 = A0[0, 1] * conj(A0[0, 1])
m21 = A0[1, 0] * conj(A0[1, 0])
report("6.3 K4: |A12|^2 = |A21|^2 = (sqrt w - 1/sqrt w)^2 = (w-1)^2/w  (and w >= 1 by 2.5, so |A12| = |A21| = sqrt w - 1/sqrt w)",
       iszero(m12 - (w - 1)**2 / w) and iszero(m21 - (w - 1)**2 / w))
report("6.4 the discriminant vanishes iff (w-1)^2 = sin^2 theta; in CM variables disc = 4 s2^2 ((s-1)^2 s2^2 - 4 s c2^2)(r c2 - i s2)^2/(s D^2)",
       iszero(disc0 - 4 * s2**2 * ((s - 1)**2 * s2**2 - 4 * s * c2**2) * zm**2 / (s * D**2)))

sumsq = sum(T[f, i] * conj(T[f, i]) for f in range(4) for i in range(4))       # sum over spins and polarisations of |T|^2, any kappa
report("6.5 textbook anchor (Klein-Nishina): at kappa = 0 the sum of |T|^2 over the sixteen elements is 8 (w + 1/w - sin^2 theta)  [= 12 at s = 3, u = 120 deg]",
       iszero(sumsq.subs(kap, 0) - 8 * (w + 1 / w - sth**2))
       and sp.simplify((8 * (w + 1 / w - sth**2)).subs({r: sqrt(3), c2: Rational(1, 2), s2: sqrt(3) / 2}) - 12) == 0)

# ----------------------------------------------------------------------------------------------------------
# 7. the Pauli term: A(u; s, kappa), t(u; s, kappa), the forward amplitude, hypothesis H3
# ----------------------------------------------------------------------------------------------------------
e_k = (1 - (1 + kap)**2) / 2
F = I * (s - 1) * c2 * s2 * zp / D                         # coefficient of e in the symbol
A11_k = A11_0 + 2 * e_k * F
A21_k = (s - 1) * zm / (r * D) * (I * (1 + kap)**2 * s2**2 + I * kap**2 / 2 * (r**2 * c2**2 - s2**2) + kap * r * c2 * s2)
report("7.1 A11(kappa) = A11(0) + 2 e F,  e = (1 - (1+kappa)^2)/2,  F = i (s-1) c2 s2 (r c2 + i s2)/D", iszero(A[0, 0] - A11_k))
report("7.2 A22(kappa) = A22(0): no dependence on kappa at all", iszero(A[1, 1] - A22_0) and sp.Poly(Num[1, 1], kap).degree() == 0)
report("7.3 A21(kappa) = ((s-1)(r c2 - i s2)/(r D)) [ i (1+kappa)^2 s2^2 + (i kappa^2/2)(s c2^2 - s2^2) + kappa r c2 s2 ]",
       iszero(A[1, 0] - A21_k))
report("7.4 A12(kappa) = -A21(kappa) for every kappa", iszero(A[0, 1] + A[1, 0]))
tk_poly = sp.Poly(red(sp.expand((ep * Num[0, 0] + em * Num[1, 1]))), kap)       # numerator of 2 t over DEN
co = {pw: cf for (pw,), cf in tk_poly.terms()}
report("7.5 H3 (symbol): t = t0 + kappa t1 + kappa^2 t2 with t1 = 2 t2 exactly, i.e. t = t0 + (kappa + kappa^2/2) t1",
       tk_poly.degree() == 2 and sp.expand(co[1] - 2 * co[2]) == 0)
report("7.6 coefficient functions: t1 = -F = -i (s-1) c2 s2 (r c2 + i s2)/D, t2 = t1/2;  t(u; s, kappa) = t(u; s, 0) + e F",
       iszero(co[1] / (2 * DEN) + F) and iszero(co[2] / (2 * DEN) + F / 2) and iszero(t_k - t_0 - e_k * F))
t_trig = (c2 * ((3 * s - 1) + (s + 1) * cu) + 2 * I * (s + 1) * s2**3 / r + I * e_k * (s - 1) * su * (r * c2 + I * s2)) / ((s + 1) + (s - 1) * cu)
report("7.7 t(u; s, kappa) = { cos(u/2)[(3s-1) + (s+1) cos u] + 2i(s+1) sin^3(u/2)/sqrt(s) + i e (s-1) sin u (sqrt(s) cos(u/2) + i sin(u/2)) } / [(s+1) + (s-1) cos u]",
       iszero(t_k - t_trig))
report("7.8 rest-frame form: t(kappa) = sqrt(w) e^{i th/2} + (cos th/sqrt w) e^{-i th/2} + i e eps sin(th) e^{i th/2}/sqrt(w)",
       iszero(t_k - (Zp + cth / w * Zm + I * e_k * eps * sth * Zp / w)))
report("7.9 rest-frame forms: A11(kappa) = (e^{i th/2}/sqrt w)(w + 1 + 2 i e eps sin th);  A21(kappa) = (eps e^{-i th/2}/sqrt w)[i(1+kappa)^2(1 - cos th) + i kappa^2 cos th + kappa sin th]",
       iszero(A[0, 0] - Zp / w * (w + 1 + 2 * I * e_k * eps * sth))
       and iszero(A[1, 0] - eps * Zm / w * (I * (1 + kap)**2 * (1 - cth) + I * kap**2 * cth + kap * sth)))
report("7.10 forward half-trace: t(0; s, kappa) = 2 for every s and kappa", sp.cancel(t_k.subs(fwd) - 2) == 0)
Tf_full = sp.diag(Matrix([[2, -I * kap**2 * eps], [I * kap**2 * eps, 2]]), Matrix([[2, I * kap**2 * eps], [-I * kap**2 * eps, 2]]))
report("7.11 forward amplitude with kappa: T(0 -> 0) = 2 + kappa^2 eps sigma_y in block 1 (basis up-normal, down-in-plane) and 2 - kappa^2 eps sigma_y in block 2 (basis up-in-plane, down-normal), eps = (s-1)/2",
       all(sp.cancel(x) == 0 for x in (Tf - Tf_full)))
# the same statement in vector form: T(0 -> 0) = 2 eps'.eps + i kappa^2 eps_gamma sigma.(eps' x eps)  (photon along x: normal = z, in-plane = y)
fw_ok = True
polv = {0: (0, 0, 1), 1: (0, 1, 0)}
sig = (sx, sy, sz)
for f_, (upf, jf) in enumerate(BASIS):
    for i_, (upi, ji) in enumerate(BASIS):
        ef, ei = polv[jf], polv[ji]
        cr = (ef[1] * ei[2] - ef[2] * ei[1], ef[2] * ei[0] - ef[0] * ei[2], ef[0] * ei[1] - ef[1] * ei[0])
        chf = Matrix([1, 0]) if upf else Matrix([0, 1])
        chi_ = Matrix([1, 0]) if upi else Matrix([0, 1])
        val = 2 * sum(a_ * b_ for a_, b_ in zip(ef, ei)) * (chf.T * chi_)[0, 0] + I * kap**2 * eps * (chf.T * (cr[0] * sig[0] + cr[1] * sig[1] + cr[2] * sig[2]) * chi_)[0, 0]
        fw_ok &= sp.cancel(Tf[f_, i_] - val) == 0
report("7.11b forward amplitude in vector form: T(0 -> 0) = 2 eps'.eps + i kappa^2 ((s-1)/2) sigma.(eps' x eps), all sixteen elements (the Low-Gell-Mann-Goldberger structure, exact at tree level)",
       fw_ok)
report("7.12 symmetries with kappa: A(-u) = A(u)^dagger, A(u + 2 pi) = -A(u)",
       mat_iszero(A.subs(s2, -s2) - A.applyfunc(conj).T) and mat_iszero(A.subs({c2: -c2, s2: -s2}, simultaneous=True) + A))
A21_fwd_m2 = sp.cancel(A[1, 0].subs(fwd).subs(kap, -2))
report("7.13 the off-diagonal elements are NOT functions of (1+kappa)^2 alone: A21(u=0) = i kappa^2 (s-1)/2, e.g. kappa = -2 and kappa = 0 have the same (1+kappa)^2 but A21(0) = 2i(s-1) and 0",
       sp.cancel(A[1, 0].subs(fwd) - I * kap**2 * (s - 1) / 2) == 0 and sp.cancel(A21_fwd_m2 - 2 * I * (s - 1)) == 0
       and sp.cancel(A[1, 0].subs(fwd).subs(kap, 0)) == 0)
disc_k = (A[0, 0] - A[1, 1])**2 + 4 * A[0, 1] * A[1, 0]
disc_claim = 4 / w * (cth - I * sth) * (eps**2 * ((1 + kap)**2 * (1 - cth) + kap**2 * cth - I * kap * sth)**2
                                        - sth**2 * (1 + e_k * eps * (cth + I * sth))**2)
report("7.14 discriminant with kappa: (Tr A)^2 - 4 det A = (4 e^{-i th}/w) { eps^2 [(1+kappa)^2 (1 - cos th) + kappa^2 cos th - i kappa sin th]^2 - sin^2 th (1 + e eps e^{i th})^2 }",
       iszero(disc_k - disc_claim))
# The Born cross-section for a spin-1/2 particle with an anomalous moment (Powell's formula; in the form of eq. (4.31a)
# of Babusci, Giordano, L'vov, Matone, Nathan, arXiv:hep-ph/9803347, with unit charge) reads
#   dsigma/dOmega = (1/2)(alpha/m)^2 (omega'/omega)^2 { omega/omega' + omega'/omega - sin^2 th + kappa (2 omega omega'/m^2)(1 - cos th)^2
#       + kappa^2 (omega omega'/m^2)[4(1 - cos th) + (1/2)(1 - cos th)^2] + kappa^3 (omega omega'/m^2)[2(1 - cos th) + sin^2 th]
#       + kappa^4 (omega omega'/(2 m^2))[1 + (1/2) sin^2 th] },
# together with (1/4) sum |M|^2 = 2 e^4 { ... } (the Klein-Nishina normalisation of 6.5).  The identity checked below is
# exact; that the published formula has this form was verified against the cited paper by the literature review.
zc = 1 - cth
powell = 8 * (w + 1 / w - sth**2 + eps * (eps / w) * (2 * kap * zc**2 + kap**2 * (4 * zc + zc**2 / 2) + kap**3 * (2 * zc + sth**2)
                                                   + kap**4 / 2 * (1 + sth**2 / 2)))
report("7.15 textbook anchor (Powell's cross-section, as quoted in the literature): sum |T|^2 = 8 { w + 1/w - sin^2 th + omega omega' [ 2 kappa z^2 + kappa^2 (4z + z^2/2) + kappa^3 (2z + sin^2 th) + (kappa^4/2)(1 + sin^2 th/2) ] }, z = 1 - cos th, omega = (s-1)/2, omega' = omega/w",
       iszero(sumsq - powell))
report("7.16 the sum of |T|^2 is not even in kappa (the terms kappa and kappa^3 of 7.15), so the sign of kappa is observable in it",
       not iszero(sumsq - sumsq.subs(kap, -kap)))

# ----------------------------------------------------------------------------------------------------------
# 8. the special point s = 3, u = 120 degrees; K6 for the symbol; the ring of three at any s
# ----------------------------------------------------------------------------------------------------------
spec = {r: sqrt(3), c2: Rational(1, 2), s2: sqrt(3) / 2}
A_spec = A.subs(spec).applyfunc(lambda x: sp.expand(sp.radsimp(sp.expand(x))))
mu2 = (1 + kap)**2
A_claim = (1 + I) / 2 * Matrix([[3 + 2 * I * e_k, -(mu2 - I * kap)], [mu2 - I * kap, 1]])
report("8.1 s = 3, u = 120 deg: A(kappa) = ((1+i)/2) [[3 + 2ie, -((1+kappa)^2 - i kappa)], [(1+kappa)^2 - i kappa, 1]],  e = (1 - (1+kappa)^2)/2",
       all(sp.expand(x) == 0 for x in (A_spec - A_claim)))
report("8.2 kappa = 0: A = ((1+i)/2) [[3, -1], [1, 1]], Tr A/2 = 1 + i, (Tr A)^2 - 4 det A = 0 (double eigenvalue 1 + i)",
       all(sp.expand(x) == 0 for x in (A_spec.subs(kap, 0) - (1 + I) / 2 * Matrix([[3, -1], [1, 1]])))
       and sp.expand((A_spec.subs(kap, 0)).trace()**2 - 4 * (A_spec.subs(kap, 0)).det()) == 0)
t_spec = sp.expand(A_spec.trace() / 2)
report("8.3 K6 (symbol): t(120 deg; s = 3, kappa) = (1 + i)(1 + i e/2)", sp.expand(t_spec - (1 + I) * (1 + I * e_k / 2)) == 0)
report("8.4 K6 (unchanged mean): t(0; s = 3, kappa) = 2", sp.cancel(t_k.subs(fwd).subs(r, sqrt(3)) - 2) == 0)
# the ring of three: E(phi) = sum_d t(2 pi d/3) e^{-i d phi}, phi = pi/3, pi, 5 pi/3  (J = 1/2, 3/2, -1/2)
t120 = t_k.subs(u120)
t240 = t_k.subs({c2: -Rational(1, 2), s2: sqrt(3) / 2})
phases = {"pi/3": Rational(1, 2) - I * sqrt(3) / 2, "pi": -1, "5pi/3": Rational(1, 2) + I * sqrt(3) / 2}     # e^{-i phi}


def ring3(ph):
    return 2 + t120 * ph + t240 * ph**2


def zero_num(expr):
    return sp.expand(sp.fraction(sp.together(expr))[0]) == 0


e_s = sp.Symbol('e', real=True)            # used only to display formulas in terms of e
Re120 = (5 * s - 3 - 3 * e_k * (s - 1)) / (2 * (s + 3))
Im120 = sqrt(3) * (3 * (s + 1) + e_k * s * (s - 1)) / (2 * r * (s + 3))
re120k, im120k = re_im(t120)
report("8.5 any s: Re t(120; kappa) = [5s - 3 - 3e(s-1)]/(2(s+3)),  Im t(120; kappa) = sqrt3 [3(s+1) + e s (s-1)]/(2 sqrt(s) (s+3))",
       zero_num(re120k - Re120) and zero_num(im120k - Im120))
report("8.6 t(240 deg) = -conj t(120 deg) (so the three sums are real)", zero_num(t240 + conj(t120)))
E_claim = {"pi/3": 2 + Re120 + sqrt(3) * Im120, "pi": 3 * ((3 - s) + e_k * (s - 1)) / (s + 3), "5pi/3": 2 + Re120 - sqrt(3) * Im120}
report("8.7 ring of three, any s and kappa: E(pi/3) = 2 + Re t + sqrt3 Im t, E(pi) = 3[(3-s) + e(s-1)]/(s+3), E(5pi/3) = 2 + Re t - sqrt3 Im t",
       all(zero_num(ring3(phases[k_]) - E_claim[k_]) for k_ in phases))
E3 = {k_: sp.expand(sp.radsimp(sp.expand(E_claim[k_].subs(r, sqrt(3))))) for k_ in phases}
K6 = {"pi/3": 3 + sqrt(3) + e_k * (sqrt(3) - 1) / 2, "pi": e_k, "5pi/3": 3 - sqrt(3) - e_k * (sqrt(3) + 1) / 2}
report("8.8 K6 (three means at s = 3): 3 + sqrt3 + e(sqrt3 - 1)/2,  e,  3 - sqrt3 - e(sqrt3 + 1)/2",
       all(sp.expand(E3[k_] - K6[k_]) == 0 for k_ in phases))
report("8.9 K1 (means at s = 3, kappa = 0): 3 + sqrt3, 0, 3 - sqrt3",
       [sp.expand(E3[k_].subs(kap, 0)) for k_ in ("pi/3", "pi", "5pi/3")] == [3 + sqrt(3), 0, 3 - sqrt(3)])

# ----------------------------------------------------------------------------------------------------------
# 9. second route for three main identities: rational parametrisation by tau = tan(u/4)
# ----------------------------------------------------------------------------------------------------------
tau = sp.Symbol('tau', real=True)
par = {c2: (1 - tau**2) / (1 + tau**2), s2: 2 * tau / (1 + tau**2)}


def iszero_tau(expr):
    n, d = sp.fraction(sp.together(expr.subs(par)))
    return sp.expand(n) == 0 and sp.expand(d) != 0


report("9.1 tan(u/4) parametrisation: K2 (t = closed form)", iszero_tau(t_0 - t_K2))
report("9.2 tan(u/4) parametrisation: K4 (discriminant)", iszero_tau(disc0 - 4 / w * ((w - 1)**2 - sth**2) * (cth - I * sth)))
report("9.3 tan(u/4) parametrisation: t(u; s, kappa) = t(u; s, 0) + e F", iszero_tau(t_k - t_K2 - e_k * F))

# ----------------------------------------------------------------------------------------------------------
# 10. independent exact evaluation at rational points, from the literal definitions
#     (sqrt(E+1) is rational when 2r is a perfect square; no symbolic reduction is used on this path)
# ----------------------------------------------------------------------------------------------------------


def T_literal(rv, cv, sv, kv):
    """T(0 -> u) at exact numbers: rv = sqrt(s), (cv, sv) = (cos(u/2), sin(u/2)), kv = kappa; literal spinors."""
    Kv, Ev = (rv**2 - 1) / (2 * rv), (rv**2 + 1) / (2 * rv)
    nrm = sqrt(Ev + 1)
    assert nrm.is_Rational
    cosu, sinu = cv**2 - sv**2, 2 * sv * cv

    def st(ca, sa):
        return (Kv, Kv * ca, Kv * sa, 0), (Ev, -Kv * ca, -Kv * sa, 0), ((0, 0, 0, 1), (0, -sa, ca, 0))

    def spinor(p, up):
        chi = Matrix([1, 0]) if up else Matrix([0, 1])
        return (nrm * chi).col_join((p[1] * sx + p[2] * sy + p[3] * sz) * chi / nrm)
    ka, pa, pola = st(1, 0)
    kb_, pb, polb = st(cosu, sinu)
    Pv = tuple(x + y for x, y in zip(pa, ka))
    qv = tuple(x - y for x, y in zip(pa, kb_))
    ds, du = mdot(Pv, Pv) - 1, mdot(qv, qv) - 1
    out = sp.zeros(4, 4)
    for f, (upf, jf) in enumerate(BASIS):
        ub = spinor(pb, upf).H * g0
        for i, (upi, ji) in enumerate(BASIS):
            e1, e2 = slash(pola[ji]), slash(polb[jf])
            V1 = e1 - kv / 2 * e1 * slash(ka)
            V2 = e2 + kv / 2 * e2 * slash(kb_)
            G = V2 * (slash(Pv) + ID) * V1 / ds + V1 * (slash(qv) + ID) * V2 / du
            out[f, i] = sp.expand((ub * G * spinor(pa, upi))[0, 0])
    return out


A_closed = Matrix([[A11_k, -A21_k], [A21_k, A22_0]])
T_closed_b1 = Matrix([[em * A_closed[0, 0], em * A_closed[0, 1]], [ep * A_closed[1, 0], ep * A_closed[1, 1]]])
T_closed = sp.zeros(4, 4)
T_closed[0, 0], T_closed[0, 1], T_closed[1, 0], T_closed[1, 1] = T_closed_b1[0, 0], T_closed_b1[0, 1], T_closed_b1[1, 0], T_closed_b1[1, 1]
T_closed[3, 3], T_closed[2, 2] = conj(T_closed_b1[0, 0]), conj(T_closed_b1[1, 1])
T_closed[3, 2], T_closed[2, 3] = -conj(T_closed_b1[0, 1]), -conj(T_closed_b1[1, 0])
pts_r = (Rational(2), Rational(9, 2), Rational(8))
pts_u = ((Rational(3, 5), Rational(4, 5)), (-Rational(5, 13), Rational(12, 13)), (Rational(8, 17), -Rational(15, 17)), (Rational(20, 29), Rational(21, 29)))
pts_k = (Rational(0), Rational(1, 3), -Rational(7, 4), Rational(2))
worst_ok, npts = True, 0
for rv in pts_r:
    for cv, sv in pts_u:
        for kv in pts_k:
            lit = T_literal(rv, cv, sv, kv)
            clo = T_closed.subs({r: rv, c2: cv, s2: sv, kap: kv})
            worst_ok &= all(sp.expand(x) == 0 for x in (lit - clo))
            npts += 1
report(f"10.1 literal definitions at {npts} exact rational points (r in 2, 9/2, 8; four angles; kappa in 0, 1/3, -7/4, 2): all sixteen elements equal the closed forms",
       worst_ok)
note(f"sections 0-10 done: {time.time() - T_START:.1f} s")

# ----------------------------------------------------------------------------------------------------------
# 11. why the means over the symmetry types of a planar ring are given by the symbol: rotation covariance
# ----------------------------------------------------------------------------------------------------------
ca, sa = sp.Symbol('ca', real=True), sp.Symbol('sa', real=True)      # cos(a/2), sin(a/2), ca^2 + sa^2 = 1


def red_a(expr):
    p = sp.Poly(sp.expand(expr), sa)
    out = 0
    for (n,), co_ in p.terms():
        out += co_ * (1 - ca**2) ** (n // 2) * sa ** (n % 2)
    return sp.expand(out)


Sig_z = sp.diag(sz, sz)
S_rot, S_inv = ca * ID - I * sa * Sig_z, ca * ID + I * sa * Sig_z      # S = exp(-i a Sigma_z/2) and its inverse
cosa, sina = ca**2 - sa**2, 2 * sa * ca


def rot(v):
    return (v[0], cosa * v[1] - sina * v[2], sina * v[1] + cosa * v[2], v[3])


units = [tuple(1 if i == j else 0 for i in range(4)) for j in range(4)]
lem1 = all(red_a(x) == 0 for x in (S_rot * S_inv - ID)) and all(
    all(red_a(x) == 0 for x in (S_rot * slash(v) * S_inv - slash(rot(v)))) for v in units)
lem2 = all(sp.expand(x) == 0 for x in (S_rot.H * g0 - g0 * S_inv))
En, px, py, pz, Nn = sp.symbols('En px py pz Nn', real=True)


def spinor_gen(p, up):
    """u(p, chi) = (N chi, (sigma.p) chi/N) with a general momentum and a general normalisation N (a function of the energy only)."""
    chi = Matrix([1, 0]) if up else Matrix([0, 1])
    return (Nn * chi).col_join((p[1] * sx + p[2] * sy + p[3] * sz) * chi / Nn)


pg = (En, px, py, pz)
lem3 = all(red_a(sp.expand(x * Nn)) == 0 for x in (S_rot * spinor_gen(pg, True) - (ca - I * sa) * spinor_gen(rot(pg), True))) and \
    all(red_a(sp.expand(x * Nn)) == 0 for x in (S_rot * spinor_gen(pg, False) - (ca + I * sa) * spinor_gen(rot(pg), False)))
cb, sb = sp.symbols('cb sb', real=True)          # cos b, sin b of a direction b
kb1, pb1, polb1 = state(cb, sb)
kb2, pb2, polb2 = state(cosa * cb - sina * sb, sina * cb + cosa * sb)       # the direction a + b
lem4 = all(sp.expand(x - y) == 0 for v, w_ in ((kb1, kb2), (pb1, pb2), (polb1[0], polb2[0]), (polb1[1], polb2[1])) for x, y in zip(rot(v), w_))
report("11.1 rotation by a about z: S = exp(-i a Sigma_z/2) obeys S vslash S^-1 = (R v)slash, S^dagger gamma_0 = gamma_0 S^-1, S u(p, up/down) = e^{-/+ i a/2} u(R p, up/down); the state at the direction a + b is the rotated state at b",
       lem1 and lem2 and lem3 and lem4)
note("  consequence: T(a -> a + u)[f, i] = e^{-i (sigma_f - sigma_i) a/2} T(0 -> u)[f, i]  (sigma = +1 up, -1 down), for any kappa;")
note("  hence in a planar ring of n directions the mean over the symmetry type J is  sum_d t(2 pi d/n) e^{-i d phi},  phi = 2 pi J/n.")

# ----------------------------------------------------------------------------------------------------------
# 12. direct check on the triangle: the 12 x 12 restricted matrix (any s, any kappa), built WITHOUT the turning basis
#     index = 4 site + basis index;  H[4b + f, 4a + i] = T(a -> b)[f, i]
# ----------------------------------------------------------------------------------------------------------
tri = [(1, 0), (-Rational(1, 2), sqrt(3) / 2), (-Rational(1, 2), -sqrt(3) / 2)]       # directions 0, 120, 240 degrees
half = [(1, 0), (Rational(1, 2), sqrt(3) / 2), (-Rational(1, 2), sqrt(3) / 2)]        # (cos, sin) of 0, 60, 120 degrees
stt = [state(*d) for d in tri]
DENc = 2 * r * (r**2 - 1) * r**2 * (r**2 + 3) / 4          # common denominator of all 144 elements
Hnum = sp.zeros(12, 12)
den_ok = True
for a in range(3):
    ka_, pa_, pola_ = stt[a]
    for b in range(3):
        kb_, pb_, polb_ = stt[b]
        Pab = tuple(x + y for x, y in zip(pa_, ka_))
        qab = tuple(x - y for x, y in zip(pa_, kb_))
        Dab, other = (r**2, (r**2 + 3) / 4) if a == b else ((r**2 + 3) / 4, r**2)
        den_ok &= sp.expand(sp.cancel(sp.expand(mdot(Pab, Pab) - 1)) - (r**2 - 1)) == 0
        den_ok &= sp.cancel(sp.expand(mdot(qab, qab) - 1) + (r**2 - 1) * Dab / r**2) == 0
        sPab, sqab = slash(Pab) + ID, slash(qab) + ID
        for f, (upf, jf) in enumerate(BASIS):
            ub = spinor_scaled(pb_, upf).H * g0
            for i, (upi, ji) in enumerate(BASIS):
                e1, e2 = slash(pola_[ji]), slash(polb_[jf])
                V1 = e1 - kap / 2 * e1 * slash(ka_)
                V2 = e2 + kap / 2 * e2 * slash(kb_)
                u1 = spinor_scaled(pa_, upi)
                Ns = sp.expand((ub * (V2 * sPab * V1) * u1)[0, 0])
                Nu = sp.expand((ub * (V1 * sqab * V2) * u1)[0, 0])
                Hnum[4 * b + f, 4 * a + i] = sp.expand((Ns * Dab - Nu * r**2) * other)
note(f"12 x 12 matrix of the triangle built (symbolic r, kappa): {time.time() - T_START:.1f} s")
report("12.1 triangle: denominators as expected (u_M - 1 = -(s-1)(s+3)/(4s) between different sites) and H is Hermitian, any s and kappa",
       den_ok and all(sp.expand(x) == 0 for x in (Hnum - Hnum.applyfunc(conj).T)))
cov_ok = True
for a in range(3):
    ph_a = tri[a][0] - I * tri[a][1]                 # e^{-i a 120 deg}
    for b in range(3):
        hc, hs = half[(b - a) % 3]
        Tab = T.subs({c2: hc, s2: hs})
        for f, (upf, jf) in enumerate(BASIS):
            for i, (upi, ji) in enumerate(BASIS):
                phase = 1 if upf == upi else (ph_a if upf else conj(ph_a))
                cov_ok &= zero_num(Hnum[4 * b + f, 4 * a + i] / DENc - phase * Tab[f, i])
report("12.2 triangle: every 4 x 4 block equals the covariance formula, H[b, a] = e^{-i (sigma_f - sigma_i) a/2} T(0 -> b - a) with T of section 1, any s and kappa",
       cov_ok)
gturn = sp.zeros(12, 12)                             # the turn by 120 degrees: site a -> a + 1, phase e^{-/+ i 60 deg} for spin up/down
for a in range(3):
    for j, (up, _) in enumerate(BASIS):
        gturn[4 * ((a + 1) % 3) + j, 4 * a + j] = (Rational(1, 2) - I * sqrt(3) / 2) if up else (Rational(1, 2) + I * sqrt(3) / 2)
report("12.3 triangle: the turn g by 120 degrees obeys g^3 = -1 and commutes with H, any s and kappa",
       (gturn**3).applyfunc(sp.expand) == -eye(12) and (gturn * Hnum - Hnum * gturn).applyfunc(sp.expand) == sp.zeros(12, 12))
Pb1 = sp.diag(*[1 if (i % 4) in (0, 1) else 0 for i in range(12)])          # projector on block 1
lam_J = {"pi/3": Rational(1, 2) - I * sqrt(3) / 2, "pi": -1, "5pi/3": Rational(1, 2) + I * sqrt(3) / 2}    # e^{-i J 120 deg}, J = 1/2, 3/2, -1/2
Pb2 = eye(12) - Pb1                                                           # projector on block 2
means_direct, PJ1, PJ2 = {}, {}, {}
proj_ok = True
for key, lam in lam_J.items():
    lam_inv = conj(lam)
    turn_part = (eye(12) + lam_inv * gturn + lam_inv**2 * gturn**2) / 3
    PJ = (turn_part * Pb1).applyfunc(sp.expand)
    PJ1[key], PJ2[key] = PJ, (turn_part * Pb2).applyfunc(sp.expand)
    proj_ok &= (PJ * PJ - PJ).applyfunc(sp.expand) == sp.zeros(12, 12) and sp.expand(PJ.trace()) == 2
    proj_ok &= (PJ2[key] * PJ2[key] - PJ2[key]).applyfunc(sp.expand) == sp.zeros(12, 12) and sp.expand(PJ2[key].trace()) == 2
    means_direct[key] = sp.expand((PJ * Hnum).trace()) / (2 * DENc)
report("12.4 triangle: the projectors on the symmetry types J = 1/2, 3/2, -1/2 (eigenvalue e^{-i J 120 deg} of g; block 1, and likewise block 2) are idempotent of trace 2",
       proj_ok)
report("12.5 triangle: Tr(P_J H)/Tr(P_J) computed directly = sum_d t(120 deg d) e^{-i d phi_J} from the symbol (phi = pi/3, pi, 5pi/3), any s and kappa; the means are real",
       all(zero_num(means_direct[k_] - E_claim[k_]) for k_ in lam_J))
M_fact = {"pi/3": 3 * (r + 1) * (3 * (s + 1) + e_k * r * (r - 1)**2) / (2 * r * (s + 3)),
          "pi": 3 * ((3 - s) + e_k * (s - 1)) / (s + 3),
          "5pi/3": 3 * (r - 1) * (3 * (s + 1) - e_k * r * (r + 1)**2) / (2 * r * (s + 3))}
report("12.6 H3 (means of the triangle, any s): M(1/2) = 3(r+1)[3(s+1) + e r (r-1)^2]/(2r(s+3)), M(3/2) = 3[(3-s) + e(s-1)]/(s+3), M(-1/2) = 3(r-1)[3(s+1) - e r (r+1)^2]/(2r(s+3)): kappa enters only through e = (1-(1+kappa)^2)/2",
       all(zero_num(means_direct[k_] - M_fact[k_]) for k_ in lam_J) and zero_num(sum(M_fact.values()) - 6))
H3m = (Hnum.subs({r: sqrt(3), kap: 0}) / DENc.subs(r, sqrt(3))).applyfunc(lambda x: sp.expand(sp.radsimp(sp.expand(x))))
exm = lambda M_: M_.applyfunc(sp.expand)
Id12 = eye(12)
pH = exm(exm(exm(H3m * H3m - 2 * Id12) * exm((H3m - (3 + sqrt(3)) * Id12)**2 - 2 * Id12)) * exm((H3m - (3 - sqrt(3)) * Id12)**2 - 2 * Id12))
levels = [sqrt(2), -sqrt(2), 3 + sqrt(3) + sqrt(2), 3 + sqrt(3) - sqrt(2), 3 - sqrt(3) + sqrt(2), 3 - sqrt(3) - sqrt(2)]
tr_ok, Hk = True, Id12
for k_ in range(6):
    tr_ok &= sp.expand(Hk.trace() - 2 * sum(sp.expand(l_**k_) for l_ in levels)) == 0
    Hk = exm(Hk * H3m)
report("12.7 K1 (s = 3, kappa = 0): H = H^dagger, p(H) = 0 for p = product over the six values 3+sqrt3 +- sqrt2, +-sqrt2, 3-sqrt3 +- sqrt2, and Tr H^k = 2 sum level^k for k = 0..5  => these six levels, each exactly twice",
       all(sp.expand(x) == 0 for x in (H3m - H3m.applyfunc(conj).T)) and pH == sp.zeros(12, 12) and tr_ok)

# the whole spectrum at s = 3 for any kappa: each symmetry type of each block is two-dimensional (12.4) and invariant (12.3),
# so its two levels are fixed by Tr(P H) and Tr(P H^2):  M +- delta,  M = Tr(P H)/2,  delta^2 = Tr(P H^2)/2 - M^2.
H3k = (Hnum.subs(r, sqrt(3)) / DENc.subs(r, sqrt(3))).applyfunc(lambda x: sp.expand(sp.radsimp(sp.expand(x))))
H3k2 = (H3k * H3k).applyfunc(sp.expand)
mu_ = 1 + kap
d2_claim = {"pi/3": ((1 - e_k) + sqrt(3) * (1 + e_k))**2 / 4 + (2 * kap**2 + mu_**2 - kap - sqrt(3) * (mu_**2 + kap))**2 / 4,
            "pi": (1 - e_k)**2 + mu_**2,
            "5pi/3": ((1 - e_k) - sqrt(3) * (1 + e_k))**2 / 4 + (2 * kap**2 + mu_**2 - kap + sqrt(3) * (mu_**2 + kap))**2 / 4}
spec1, spec2, lev_ok = set(), set(), True
for key in lam_J:
    m1 = sp.expand((PJ1[key] * H3k).trace() / 2)
    v1 = sp.expand((PJ1[key] * H3k2).trace() / 2 - m1**2)
    lev_ok &= sp.expand(m1 - K6[key]) == 0 and sp.expand(v1 - d2_claim[key]) == 0
    spec1.add((m1, v1))
    m2 = sp.expand((PJ2[key] * H3k).trace() / 2)
    spec2.add((m2, sp.expand((PJ2[key] * H3k2).trace() / 2 - m2**2)))
report("12.8 s = 3, any kappa: the levels of block 1 are M_J +- delta_J with M_J of K6 and delta(3/2)^2 = (1-e)^2 + (1+kappa)^2, delta(+-1/2)^2 = [(1-e) +- sqrt3 (1+e)]^2/4 + [2 kappa^2 + (1+kappa)^2 - kappa -+ sqrt3 ((1+kappa)^2 + kappa)]^2/4; block 2 has the same three pairs (M, delta^2), so every level is twofold",
       lev_ok and spec1 == spec2)
report("12.9 at kappa = 0 all three delta^2 equal 2 (the branches M_J +- sqrt2 of K1); delta(+-1/2) is not a function of (1+kappa)^2 alone, delta(3/2) is",
       all(sp.expand(d2_claim[k_].subs(kap, 0) - 2) == 0 for k_ in lam_J)
       and sp.expand(d2_claim["pi/3"] - d2_claim["pi/3"].subs(kap, -2 - kap)) != 0
       and sp.expand(d2_claim["pi"] - d2_claim["pi"].subs(kap, -2 - kap)) == 0)
note(f"sections 11-12 done: {time.time() - T_START:.1f} s")

# ----------------------------------------------------------------------------------------------------------
# 13. negative controls: the zero test must REJECT deliberately wrong statements (OK = rejected)
# ----------------------------------------------------------------------------------------------------------
t_wrong = (c2 * ((3 * s + 1) + (s + 1) * cu) + 2 * I * (s + 1) * s2**3 / r) / ((s + 1) + (s - 1) * cu)
report("13.1 control: K2 with (3s - 1) replaced by (3s + 1) is rejected", not iszero(t_0 - t_wrong))
report("13.2 control: Re t = 2 cos(u/2) is rejected at s = 2 and at s = 4, accepted at s = 3",
       (not iszero((ret0 - 2 * c2).subs(r, sqrt(2)))) and (not iszero((ret0 - 2 * c2).subs(r, 2))) and iszero((ret0 - 2 * c2).subs(r, sqrt(3))))
report("13.3 control: K3 with (5s - 3) replaced by (5s - 2) is rejected", sp.cancel(sp.together(ret120 - (5 * s - 2) / (2 * (s + 3)))) != 0)
report("13.4 control: K4 with sin^2(theta) replaced by sin(theta) is rejected, and with e^{-i theta} replaced by e^{+i theta}",
       (not iszero(disc0 - 4 / w * ((w - 1)**2 - sth) * (cth - I * sth))) and (not iszero(disc0 - 4 / w * ((w - 1)**2 - sth**2) * (cth + I * sth))))
report("13.5 control: A12 = +A21 is rejected; 'A11 independent of kappa' is rejected; 't linear in e with coefficient 2F' is rejected",
       (not iszero(A[0, 1] - A[1, 0])) and (not iszero(A[0, 0] - A11_0)) and (not iszero(t_k - t_0 - 2 * e_k * F)))
report("13.6 control: K6 with e replaced by -kappa (its linear part) is rejected", sp.expand(t_spec - (1 + I) * (1 - I * kap / 2)) != 0)
report("13.7 control: 'A21 depends on kappa only through (1+kappa)^2' is rejected: A21(kappa) - A21(-2 - kappa) is not zero",
       not iszero(A[1, 0] - A[1, 0].subs(kap, -2 - kap)))
report("13.8 positive counterpart: t(kappa) = t(-2 - kappa), A11(kappa) = A11(-2 - kappa), A22(kappa) = A22(-2 - kappa) hold identically",
       iszero(t_k - t_k.subs(kap, -2 - kap)) and iszero(A[0, 0] - A[0, 0].subs(kap, -2 - kap)) and iszero(A[1, 1] - A[1, 1].subs(kap, -2 - kap)))

# ----------------------------------------------------------------------------------------------------------
note(f"closed forms (D = s c2^2 + s2^2, c2 = cos(u/2), s2 = sin(u/2), r = sqrt s, e = (1 - (1+kappa)^2)/2):")
note("  A11 = (r c2 + i s2)(D + s)/(r D) + 2 e F,   F = i (s-1) c2 s2 (r c2 + i s2)/D")
note("  A22 = [(s-1) s2^2 (r c2 + i s2) + 2 (s c2^2 - s2^2)(r c2 - i s2)]/(r D)            (no kappa)")
note("  A21 = -A12 = ((s-1)(r c2 - i s2)/(r D)) [ i (1+kappa)^2 s2^2 + (i kappa^2/2)(s c2^2 - s2^2) + kappa r c2 s2 ]")
note("  t   = t(u; s, 0) + e F,   t(0; s, kappa) = 2")
note("  triangle, any s: M(1/2) = 3(r+1)[3(s+1) + e r (r-1)^2]/(2r(s+3)),  M(3/2) = 3[(3-s) + e(s-1)]/(s+3),  M(-1/2) = 3(r-1)[3(s+1) - e r (r+1)^2]/(2r(s+3))")
note(f"total: {COUNT['OK']} OK, {COUNT['FAIL']} FAIL, {time.time() - T_START:.1f} s")
sys.exit(1 if COUNT["FAIL"] else 0)
