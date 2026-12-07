#!/usr/bin/env python3
"""compton_groups_exact.py - exact symmetry analysis of the restricted tree-level Compton matrix.

Written during the independent audit of docs/AMPLITUDE_RING_EN.md (December 2026) with an implementation of the
restricted matrix that is separate from scripts/koide_bridges.py; it derives exactly the statements of that
document about the triangle and the tetrahedron (levels at every energy, symmetry types, the zero level of the
tetrahedron, the Pauli term) and several statements about the planar symbol.

Self-contained.  Run:   python3 -B scripts/compton_groups_exact.py            (about half a minute)
                        python3 -B scripts/compton_groups_exact.py --dump     (also writes generators_exact.txt next to this file)

Every check prints ONE line that ends in OK or FAIL.  Lines starting with '#' are comments (tables, values).

What is exact and what is numerical
  * All group theory and all statements about my own matrix are EXACT: numbers are polynomials in r = sqrt(s) and
    ka (= kappa) with coefficients in the field K = Q(i, sqrt2, sqrt3), stored in a canonical form, so that
    "expression == 0" is an exact test.  The restricted matrix is H = Nt/den with Nt a matrix of such polynomials
    and den a polynomial in r; an identity "for all s" (and all kappa) is a polynomial identity checked coefficient
    by coefficient.
  * The main script (koide_bridges.py, in the same directory) is used only for floating-point comparison.

Conventions (those of the project): units m = 1;
  T = ubar(p2)[ V2 (Pslash + 1) V1/(s - 1) + V1 (qslash + 1) V2/(u_M - 1) ] u(p1),  P = p1 + k1, q = p1 - k2,
  V1 = eps1slash - (ka/2) eps1slash k1slash (absorbed photon), V2 = eps2slash + (ka/2) eps2slash k2slash (emitted),
  Dirac representation, u(p, chi) = (sqrt(E+1) chi, sigma.p chi/sqrt(E+1)); centre-of-mass frame, photon kap n,
  electron -kap n; index of a state = 4*site + 2*spin + polarisation (spin 0 = up along z; polarisation 0 = e1,
  1 = e2; e1 = unit(z x n), e2 = n x e1).

Group action used here (it is checked, not assumed, that it commutes with H):
  D(g, U)|n, chi, e> = eta^[g improper] |g n, U chi, g e>,
  g in O(3) a symmetry of the set of directions, U in SU(2) a lift of the proper rotation det(g) g
  (U sigma_k U^+ = sum_j R_jk sigma_j), polarisation = polar vector (e -> g e, so e -> -e under inversion),
  eta = +1 = intrinsic parity of the electron (gamma0 u(p, chi) = + u(-p, chi)).

Sections of the output
  E..  engine and conventions;
  T..  triangle (double group of D3h, order 24): generators, representation, characters, 12 = 2 E1/2 + 2 E3/2 + 2 E5/2,
       projectors, means, dictionary to the project's (parity block, J) labels, other frames and spin axes, by-products;
  Q..  tetrahedron (double group of Td, order 48): the same, 16 = G6 + G7 + 3 G8, by-products (levels, zero modes, kappa);
  S..  by-products outside the label: the planar symbol at general angle (K2, K4, H3), the vertex identity (K8).

Names of the irreps (defined by their characters on an element (g, U), no table needed)
  D3h:  E1/2: tr U (the electron spinor itself, 'even');  E5/2: det(g) tr U ('odd' = E1/2 times a pseudoscalar);
        E3/2: tr U^3 (the pair m = +-3/2).     [Koster-type numbering, quoted from memory: Gamma7, Gamma8, Gamma9]
  Td:   G6: tr U;  G7: det(g) tr U;  G8: (tr U)^3 - 2 tr U (spin 3/2).

Main results (all exact unless marked numerical)
  triangle, all s:   mean(E1/2) = 9(r-1)(r^2+1)/(2r(r^2+3)), mean(E3/2) = -3(r^2-3)/(r^2+3), mean(E5/2) = 9(r+1)(r^2+1)/(2r(r^2+3));
                     s = 3: 3 - sqrt3, 0, 3 + sqrt3.   Dictionary: (block 1, J=+1/2) and (block 2, J=-1/2) = E5/2;
                     (block 1, 3/2) and (block 2, 3/2) = E3/2;  (block 1, J=-1/2) and (block 2, J=+1/2) = E1/2.
  tetrahedron, all s: G6 = (8/(s+2))(s - 1/sqrt s) [4 - sqrt2 at s = 2], G7 = (8/(s+2))(s + 1/sqrt s) [4 + sqrt2],
                     mean of G8 = 16/(3(s+2)) [4/3];  G8 levels -4(s-1)/(s+2), 0, 4(s+3)/(s+2).
  With the opposite intrinsic parity of the electron the names E1/2 <-> E5/2 and G6 <-> G7 are interchanged.
"""
import sys
import os
import math
import cmath
import time
import random
from fractions import Fraction as Fr

sys.dont_write_bytecode = True
SNAP = os.path.dirname(os.path.abspath(__file__))        # the directory of this file: koide_bridges.py is imported from it
TOL = 1e-12
T_START = time.time()

# =====================================================================================================================
# 1.  Exact arithmetic: polynomials in r, ka over K = Q(i, sqrt2, sqrt3)
#     key = (deg_r << 8) | (deg_ka << 3) | e ;  e: bit0 = i, bit1 = sqrt2, bit2 = sqrt3
# =====================================================================================================================
_FT = [[0] * 8 for _ in range(8)]
for _a in range(8):
    for _b in range(8):
        _f = 1
        if _a & 1 and _b & 1:
            _f = -_f
        if _a & 2 and _b & 2:
            _f *= 2
        if _a & 4 and _b & 4:
            _f *= 3
        _FT[_a][_b] = _f


def _mul_acc(acc, da, db):
    get = acc.get
    for ka_, va in da.items():
        ha = ka_ >> 3
        ea = ka_ & 7
        row = _FT[ea]
        for kb_, vb in db.items():
            eb = kb_ & 7
            k = ((ha + (kb_ >> 3)) << 3) | (ea ^ eb)
            f = row[eb]
            v = va * vb
            if f != 1:
                v = v * f
            acc[k] = get(k, 0) + v


def _clean(d):
    out = {}
    for k, v in d.items():
        if v != 0:
            if type(v) is Fr and v.denominator == 1:
                v = v.numerator
            out[k] = v
    return out


class P:
    __slots__ = ("d", "_h")

    def __init__(self, d=None):
        self.d = d if d is not None else {}
        self._h = None

    @staticmethod
    def const(x):
        if isinstance(x, P):
            return x
        if x == 0:
            return P()
        if isinstance(x, Fr) and x.denominator == 1:
            x = x.numerator
        return P({0: x})

    def __add__(self, o):
        if not isinstance(o, P):
            o = P.const(o)
        d = dict(self.d)
        get = d.get
        for k, v in o.d.items():
            d[k] = get(k, 0) + v
        return P(_clean(d))

    __radd__ = __add__

    def __neg__(self):
        return P({k: -v for k, v in self.d.items()})

    def __sub__(self, o):
        if not isinstance(o, P):
            o = P.const(o)
        d = dict(self.d)
        get = d.get
        for k, v in o.d.items():
            d[k] = get(k, 0) - v
        return P(_clean(d))

    def __rsub__(self, o):
        return P.const(o) - self

    def __mul__(self, o):
        if not isinstance(o, P):
            if o == 0:
                return P()
            return P(_clean({k: v * o for k, v in self.d.items()}))
        if not self.d or not o.d:
            return P()
        acc = {}
        _mul_acc(acc, self.d, o.d)
        return P(_clean(acc))

    __rmul__ = __mul__

    def __truediv__(self, o):
        """Division by a rational number only."""
        if isinstance(o, P):
            o = o.as_rational()
        return self * (Fr(1) / Fr(o))

    def __pow__(self, n):
        out = P.const(1)
        for _ in range(n):
            out = out * self
        return out

    def conj(self):
        return P({k: (-v if k & 1 else v) for k, v in self.d.items()})

    def __bool__(self):
        return bool(self.d)

    def __eq__(self, o):
        if not isinstance(o, P):
            o = P.const(o)
        return self.d == o.d

    def __hash__(self):
        if self._h is None:
            self._h = hash(frozenset(self.d.items()))
        return self._h

    def is_const(self):
        return all(k < 8 for k in self.d)

    def as_rational(self):
        if not self.d:
            return Fr(0)
        if list(self.d.keys()) != [0]:
            raise ValueError("not a rational number: %s" % fmt(self))
        return Fr(self.d[0])

    def deg_r(self):
        return max((k >> 8 for k in self.d), default=-1)

    def deg_ka(self):
        return max(((k >> 3) & 31 for k in self.d), default=-1)

    def coeff_ka(self, j):
        return P({(k & ~(31 << 3)): v for k, v in self.d.items() if ((k >> 3) & 31) == j})

    def coeff_r(self, j):
        return P({(k & 255): v for k, v in self.d.items() if (k >> 8) == j})

    def div_rm1(self):
        """Exact division by (r - 1); raises if the remainder is not zero."""
        out = P()
        carry = P()
        for j in range(self.deg_r(), 0, -1):
            carry = self.coeff_r(j) + carry
            out = out + carry * P({(j - 1) << 8: 1})
        if self.coeff_r(0) + carry:
            raise ValueError("not divisible by r - 1")
        return out

    def subs_r(self, rv):
        out = {}
        pw = {0: P.const(1)}
        for j in range(1, self.deg_r() + 1):
            pw[j] = pw[j - 1] * rv
        for k, v in self.d.items():
            _mul_acc(out, {k & 255: v}, pw[k >> 8].d)
        return P(_clean(out))

    def to_complex(self, r=0.0, ka=0.0):
        tot = 0j
        for k, v in self.d.items():
            tot += float(v) * _BASIS_C[k & 7] * r ** (k >> 8) * ka ** ((k >> 3) & 31)
        return tot


_BASIS_C = [1, 1j, math.sqrt(2), 1j * math.sqrt(2), math.sqrt(3), 1j * math.sqrt(3), math.sqrt(6), 1j * math.sqrt(6)]
_NAMES = ["", "i", "√2", "i√2", "√3", "i√3", "√6", "i√6"]


def fmt(p):
    """Readable exact form."""
    if not isinstance(p, P):
        return str(p)
    if not p.d:
        return "0"
    parts = []
    for k in sorted(p.d):
        v = Fr(p.d[k])
        mono = _NAMES[k & 7]
        if k >> 8:
            mono += "r" + ("^%d" % (k >> 8) if (k >> 8) > 1 else "")
        j = (k >> 3) & 31
        if j:
            mono += "ka" + ("^%d" % j if j > 1 else "")
        a = abs(v)
        if not mono:
            body = str(a)
        else:
            body = (str(a.numerator) if a.numerator != 1 else "") + mono + ("/%d" % a.denominator if a.denominator != 1 else "")
        parts.append(("-" if v < 0 else "+", body))
    s = ("-" if parts[0][0] == "-" else "") + parts[0][1]
    for sg, body in parts[1:]:
        s += " %s %s" % (sg, body)
    return s


ZERO = P()
ONE = P.const(1)
I1 = P({1: 1})
S2 = P({2: 1})
S3 = P({4: 1})
S6 = P({6: 1})
R = P({1 << 8: 1})
KA = P({1 << 3: 1})
H_ = Fr(1, 2)


def C(x):
    return P.const(x)


def kinv(z):
    """Inverse of a non-zero element of K."""
    assert z.is_const() and z
    num = ONE
    den = z
    for bit in (4, 2, 1):                       # sqrt3 -> -sqrt3, sqrt2 -> -sqrt2, i -> -i
        c = P({k: (-v if k & bit else v) for k, v in den.d.items()})
        num = num * c
        den = den * c
    return num * (Fr(1) / den.as_rational())


# ---- matrices = lists of lists of P
def mzero(n, m=None):
    m = n if m is None else m
    return [[ZERO] * m for _ in range(n)]


def meye(n):
    return [[ONE if i == j else ZERO for j in range(n)] for i in range(n)]


def mmul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    rows = [[(j, B[k][j].d) for j in range(p) if B[k][j].d] for k in range(m)]
    out = []
    for i in range(n):
        accs = [None] * p
        Ai = A[i]
        for k in range(m):
            da = Ai[k].d
            if not da:
                continue
            for j, db in rows[k]:
                acc = accs[j]
                if acc is None:
                    acc = accs[j] = {}
                _mul_acc(acc, da, db)
        out.append([P(_clean(a)) if a else ZERO for a in accs])
    return out


def madd(A, B):
    return [[x + y for x, y in zip(ra, rb)] for ra, rb in zip(A, B)]


def msub(A, B):
    return [[x - y for x, y in zip(ra, rb)] for ra, rb in zip(A, B)]


def mscale(A, p):
    return [[x * p for x in ra] for ra in A]


def mdag(A):
    return [[A[i][j].conj() for i in range(len(A))] for j in range(len(A[0]))]


def mT(A):
    return [list(r_) for r_ in zip(*A)]


def mtr(A):
    t = ZERO
    for i in range(len(A)):
        t = t + A[i][i]
    return t


def mtrprod(A, B):
    """tr(A B)."""
    acc = {}
    for i in range(len(A)):
        Ai = A[i]
        for k in range(len(B)):
            da = Ai[k].d
            if da:
                db = B[k][i].d
                if db:
                    _mul_acc(acc, da, db)
    return P(_clean(acc))


def miszero(A):
    return all(not x.d for ra in A for x in ra)


def meq(A, B):
    return all(x.d == y.d for ra, rb in zip(A, B) for x, y in zip(ra, rb))


def mkey(A):
    return tuple(x for ra in A for x in ra)


def mvec(A, v):
    return [sum((A[i][k] * v[k] for k in range(len(v)) if A[i][k].d and v[k].d), ZERO) for i in range(len(A))]


def vdot(u, v):
    acc = {}
    for x, y in zip(u, v):
        if x.d and y.d:
            _mul_acc(acc, x.d, y.d)
    return P(_clean(acc))


def cross(a, b):
    return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]


def det3(g):
    return (g[0][0] * (g[1][1] * g[2][2] - g[1][2] * g[2][1]) - g[0][1] * (g[1][0] * g[2][2] - g[1][2] * g[2][0])
            + g[0][2] * (g[1][0] * g[2][1] - g[1][1] * g[2][0]))


def comm(A, B):
    return msub(mmul(A, B), mmul(B, A))


def to_np(A, r=0.0, ka=0.0):
    import numpy as np
    return np.array([[x.to_complex(r, ka) for x in ra] for ra in A], dtype=complex)


def M(rows):
    return [[C(x) for x in row] for row in rows]


# =====================================================================================================================
# 2.  Dirac algebra and the restricted Compton matrix, exactly  (my own implementation of the stated conventions)
# =====================================================================================================================
SIG = [[[ZERO, ONE], [ONE, ZERO]], [[ZERO, -I1], [I1, ZERO]], [[ONE, ZERO], [ZERO, -ONE]]]
G0 = [[ONE, ZERO, ZERO, ZERO], [ZERO, ONE, ZERO, ZERO], [ZERO, ZERO, -ONE, ZERO], [ZERO, ZERO, ZERO, -ONE]]
GAM = []
for _s in SIG:
    _g = mzero(4)
    for _i in range(2):
        for _j in range(2):
            _g[_i][2 + _j] = _s[_i][_j]
            _g[2 + _i][_j] = -_s[_i][_j]
    GAM.append(_g)
ID4 = meye(4)
ZV = [ZERO, ZERO, ONE]
XV = [ONE, ZERO, ZERO]


def sigdot(v):
    out = mzero(2)
    for k in range(3):
        if v[k].d:
            out = madd(out, mscale(SIG[k], v[k]))
    return out


def gamdot(v):
    out = mzero(4)
    for k in range(3):
        if v[k].d:
            out = madd(out, mscale(GAM[k], v[k]))
    return out


def make_site(n, e1, e2, chi=None):
    return {"n": n, "e": [e1, e2], "chi": chi if chi is not None else [[ONE, ZERO], [ZERO, ONE]]}


def spinor_W(site, sp):
    """W = sqrt(2r) u(p, chi) for p = -kap n:  W = ((r + 1) chi, -(r - 1)(sigma.n) chi)   [E + 1 = (r + 1)^2/(2r)]."""
    chi = site["chi"][sp]
    low = mvec(sigdot(site["n"]), chi)
    return [(R + 1) * chi[0], (R + 1) * chi[1], -(R - 1) * low[0], -(R - 1) * low[1]]


def bar(W):
    return [W[0].conj(), W[1].conj(), -W[2].conj(), -W[3].conj()]


def restricted_exact(sites, with_ka=False):
    """(Nt, den) with H = Nt/den.
    Pslash + 1 = r gamma0 + 1;  2r (qslash + 1) = 2 gamma0 + (r^2 - 1)(n_a + n_b).gamma + 2r;
    s - 1 = r^2 - 1;  u_M - 1 = -(r^2 - 1) D_ab/(2 r^2),  D_ab = (r^2 + 1) + (n_a.n_b)(r^2 - 1);
    kslash = ((r^2 - 1)/(2r)) (gamma0 - n.gamma);  with ka the vertices carry the common factor 1/(4r)."""
    N = len(sites)
    r2m1 = R * R - 1
    Vabs, Vem = {}, {}
    for a, st in enumerate(sites):
        kf = msub(G0, gamdot(st["n"]))
        for lam in range(2):
            E = mscale(gamdot(st["e"][lam]), -1)             # eps-slash for eps = (0, e)
            if with_ka:
                Ek = mscale(mmul(E, kf), KA * r2m1)
                Vabs[a, lam] = msub(mscale(E, 4 * R), Ek)
                Vem[a, lam] = madd(mscale(E, 4 * R), Ek)
            else:
                Vabs[a, lam] = E
                Vem[a, lam] = E
    vden = 16 * R * R if with_ka else ONE
    W = {(a, sp): spinor_W(st, sp) for a, st in enumerate(sites) for sp in range(2)}
    Wb = {k: bar(v) for k, v in W.items()}
    cab = {(a, b): vdot(sites[a]["n"], sites[b]["n"]) for a in range(N) for b in range(N)}
    Dpoly = {}
    for c in cab.values():
        if c not in Dpoly:
            Dpoly[c] = (R * R + 1) + c * r2m1
    Dall = ONE
    for Dp in Dpoly.values():
        Dall = Dall * Dp
    Dother = {}
    for c in Dpoly:
        o = ONE
        for c2, Dp in Dpoly.items():
            if c2 != c:
                o = o * Dp
        Dother[c] = o
    den = 2 * R * r2m1 * vden * Dall
    PS = madd(mscale(G0, R), ID4)
    rs = {(a, sp, lam): mvec(Vabs[a, lam], W[a, sp]) for a in range(N) for sp in range(2) for lam in range(2)}
    ls = {}
    for b in range(N):
        for sp in range(2):
            for lam in range(2):
                V = Vem[b, lam]
                ls[b, sp, lam] = [vdot(Wb[b, sp], [V[i][j] for i in range(4)]) for j in range(4)]
    Nt = mzero(4 * N)
    for a in range(N):
        for b in range(N):
            c = cab[a, b]
            Dab, Do = Dpoly[c], Dother[c]
            nsum = [x + y for x, y in zip(sites[a]["n"], sites[b]["n"])]
            Q = madd(madd(mscale(G0, 2), mscale(gamdot(nsum), r2m1)), mscale(ID4, 2 * R))
            lu = {}
            for spf in range(2):
                for li in range(2):
                    V = Vabs[a, li]
                    lu[spf, li] = [vdot(Wb[b, spf], [V[i][j] for i in range(4)]) for j in range(4)]
            ru = {}
            for spi in range(2):
                for lf in range(2):
                    ru[spi, lf] = mvec(Q, mvec(Vem[b, lf], W[a, spi]))
            for spi in range(2):
                for li in range(2):
                    col = 4 * a + 2 * spi + li
                    rsv = mvec(PS, rs[a, spi, li])
                    for spf in range(2):
                        for lf in range(2):
                            row = 4 * b + 2 * spf + lf
                            S = vdot(ls[b, spf, lf], rsv)             # ubar V2 (Pslash+1) V1 u   (times normalisations)
                            U = vdot(lu[spf, li], ru[spi, lf])        # ubar V1 2r(qslash+1) V2 u
                            Nt[row][col] = (Dab * S - R * U) * Do
    return Nt, den


# =====================================================================================================================
# 3.  Geometry, frames, groups
# =====================================================================================================================
def ksqrt_inv(q):
    """1/sqrt(q) for a positive rational q whose square root lies in K."""
    q = Fr(q)
    for base, val in ((ONE, 1), (S2, 2), (S3, 3), (S6, 6)):
        t = q / val
        a, b = t.numerator, t.denominator
        if math.isqrt(a) ** 2 == a and math.isqrt(b) ** 2 == b:
            return kinv(base * Fr(math.isqrt(a), math.isqrt(b)))
    raise ValueError("square root not in K")


def project_frame(n, use_x=False):
    """The frames of the project's site(): e1 = unit(z x n) (or unit(x x n)), e2 = n x e1."""
    zc = cross(XV if use_x else ZV, n)
    inv = ksqrt_inv(vdot(zc, zc).as_rational())
    e1 = [x * inv for x in zc]
    return e1, cross(n, e1)


def tri_sites_project():
    ns = [[ONE, ZERO, ZERO], [C(-H_), S3 * H_, ZERO], [C(-H_), -S3 * H_, ZERO]]      # angles 0, 120, 240 degrees
    return [make_site(n, *project_frame(n)) for n in ns]


TET_V = ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))


def tet_sites_project(use_x=False):
    return [make_site(n, *project_frame(n, use_x)) for n in ([S3 * Fr(x, 3) for x in v] for v in TET_V)]


def gmul(x, y):
    return (mmul(x[0], y[0]), mmul(x[1], y[1]))


def gkey(x):
    return mkey(x[0]) + mkey(x[1])


def ginv(x):
    return (mT(x[0]), mdag(x[1]))


def closure(gens):
    e = (meye(3), meye(2))
    elems = {gkey(e): e}
    frontier = [e]
    while frontier:
        new = []
        for x in frontier:
            for h in gens:
                y = gmul(h, x)
                k = gkey(y)
                if k not in elems:
                    elems[k] = y
                    new.append(y)
        frontier = new
    return list(elems.values())


def lift_ok(x):
    """g orthogonal, det(g) = +-1, U in SU(2), and U sigma_k U^+ = sum_j R_jk sigma_j with R = det(g) g."""
    g, U = x
    d = det3(g)
    if d != ONE and d != -ONE:
        return False
    if not meq(mmul(g, mT(g)), meye(3)) or not meq(mmul(U, mdag(U)), meye(2)):
        return False
    if U[0][0] * U[1][1] - U[0][1] * U[1][0] != ONE:
        return False
    Rm = mscale(g, d)
    for k in range(3):
        lhs = mmul(mmul(U, SIG[k]), mdag(U))
        rhs = mzero(2)
        for j in range(3):
            rhs = madd(rhs, mscale(SIG[j], Rm[j][k]))
        if not meq(lhs, rhs):
            return False
    return True


def D3h_gens():
    """C3 = turn by 120 deg about z, U = exp(-i pi sigma_z/3);  C2' = turn by 180 deg about x, U = -i sigma_x;
    sigma_h = reflection z -> -z = inversion x (turn by 180 deg about z), U = -i sigma_z."""
    C3 = (M([[-H_, -S3 * H_, 0], [S3 * H_, -H_, 0], [0, 0, 1]]), M([[(ONE - I1 * S3) * H_, 0], [0, (ONE + I1 * S3) * H_]]))
    C2x = (M([[1, 0, 0], [0, -1, 0], [0, 0, -1]]), M([[0, -I1], [-I1, 0]]))
    sh = (M([[1, 0, 0], [0, 1, 0], [0, 0, -1]]), M([[-I1, 0], [0, I1]]))
    return {"C3": C3, "C2'": C2x, "sigma_h": sh}


def Td_gens():
    """C3 = turn by 120 deg about (1,1,1) (x -> y -> z), U = (1 - i(sx + sy + sz))/2;
    S4 = (x,y,z) -> (-y, x, -z) = inversion x (turn by -90 deg about z), U = exp(+i pi sigma_z/4);
    sigma_d = (x,y,z) -> (y, x, z) = inversion x (turn by 180 deg about (1,-1,0)), U = -i (sx - sy)/sqrt2."""
    C3 = (M([[0, 0, 1], [1, 0, 0], [0, 1, 0]]), M([[(ONE - I1) * H_, (-ONE - I1) * H_], [(ONE - I1) * H_, (ONE + I1) * H_]]))
    S4 = (M([[0, -1, 0], [1, 0, 0], [0, 0, -1]]), M([[(ONE + I1) * S2 * H_, 0], [0, (ONE - I1) * S2 * H_]]))
    sd = (M([[0, 1, 0], [1, 0, 0], [0, 0, 1]]), M([[0, (ONE - I1) * S2 * H_], [(-ONE - I1) * S2 * H_, 0]]))
    return {"C3": C3, "S4": S4, "sigma_d": sd}


def classes(G):
    keys = {gkey(x): i for i, x in enumerate(G)}
    seen = {}
    out = []
    for i, x in enumerate(G):
        if i in seen:
            continue
        cl = set()
        for h in G:
            cl.add(keys[gkey(gmul(gmul(h, x), ginv(h)))])
        for j in cl:
            seen[j] = len(out)
        out.append(sorted(cl))
    return out


def rep_matrix(g, U, sites, eta=1):
    """<b, s', l'| D(g, U) |a, s, l> = [b = g(a)] (chi_b,s'^+ U chi_a,s) (e_b,l' . g e_a,l) eta^[g improper]."""
    N = len(sites)
    D = mzero(4 * N)
    improper = (det3(g) == -ONE)
    for a, st in enumerate(sites):
        gn = mvec(g, st["n"])
        b = [j for j in range(N) if all(x == y for x, y in zip(sites[j]["n"], gn))]
        if len(b) != 1:
            raise ValueError("g does not map the set of directions to itself")
        b = b[0]
        sb = sites[b]
        for sp in range(2):
            Uchi = mvec(U, st["chi"][sp])
            for spf in range(2):
                amp_s = vdot([x.conj() for x in sb["chi"][spf]], Uchi)
                if not amp_s:
                    continue
                for lam in range(2):
                    ge = mvec(g, st["e"][lam])
                    for lf in range(2):
                        amp_p = vdot(sb["e"][lf], ge)
                        if amp_p:
                            v = amp_s * amp_p
                            if improper and eta != 1:
                                v = v * eta
                            D[4 * b + 2 * spf + lf][4 * a + 2 * sp + lam] = v
    return D


def tr2(U):
    return U[0][0] + U[1][1]


# characters of the spinor (double-valued) irreps, as functions of the element (g, U) of the double group
IRR_D3H = {
    "E1/2": (2, lambda g, U: tr2(U)),                              # even spinor D(1/2,+) restricted to D3h
    "E3/2": (2, lambda g, U: tr2(mmul(U, mmul(U, U)))),            # the pair m = +-3/2 of D(3/2)
    "E5/2": (2, lambda g, U: det3(g) * tr2(U)),                    # odd spinor D(1/2,-) restricted to D3h
}
IRR_TD = {
    "G6": (2, lambda g, U: tr2(U)),                                # even spinor D(1/2,+) restricted to Td
    "G7": (2, lambda g, U: det3(g) * tr2(U)),                      # odd spinor D(1/2,-) restricted to Td
    "G8": (4, lambda g, U: tr2(U) ** 3 - 2 * tr2(U)),              # D(3/2) restricted to Td (either parity)
}


def projectors(G, Ds, irr):
    n = len(G)
    dim = len(Ds[0])
    out = {}
    for name, (d, f) in irr.items():
        Pm = mzero(dim)
        for x, D in zip(G, Ds):
            cc = f(*x).conj()
            if cc:
                Pm = madd(Pm, mscale(D, cc))
        out[name] = mscale(Pm, Fr(d, n))
    return out


def quat(a0, a1, a2, a3):
    """SU(2) matrix (a0 + i(a1 sx + a2 sy + a3 sz))/|a| with rational |a|."""
    n2 = a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3
    n = math.isqrt(n2)
    assert n * n == n2
    f = Fr(1, n)
    return [[(C(a0) + I1 * a3) * f, (I1 * a1 + C(a2)) * f], [(I1 * a1 - C(a2)) * f, (C(a0) - I1 * a3) * f]]


def alt_sites(sites, spin, rot, flip=None, swap=None):
    """Other local bases: spin basis = columns of spin[a]; e1' = c e1 + s e2, e2' = -s e1 + c e2, then optional
    reversal of e2' and optional interchange e1' <-> e2'."""
    out = []
    for a, st in enumerate(sites):
        V = spin[a % len(spin)]
        chi = [[V[0][0], V[1][0]], [V[0][1], V[1][1]]]
        c, s_ = rot[a % len(rot)]
        e1 = [c * x + s_ * y for x, y in zip(st["e"][0], st["e"][1])]
        e2 = [-s_ * x + c * y for x, y in zip(st["e"][0], st["e"][1])]
        if flip and flip[a % len(flip)]:
            e2 = [-x for x in e2]
        if swap and swap[a % len(swap)]:
            e1, e2 = e2, e1
        out.append(make_site(st["n"], e1, e2, chi))
    return out


def basis_change(old, new):
    """W with |new state> = sum W |old state>;  block diagonal in the site."""
    N = len(old)
    W = mzero(4 * N)
    for a in range(N):
        for sp in range(2):
            for spo in range(2):
                as_ = vdot([x.conj() for x in old[a]["chi"][spo]], new[a]["chi"][sp])
                for l in range(2):
                    for lo in range(2):
                        W[4 * a + 2 * spo + lo][4 * a + 2 * sp + l] = as_ * vdot(old[a]["e"][lo], new[a]["e"][l])
    return W


def lagrange_eval(nodes, values, x):
    """Value at x of the polynomial of degree < len(nodes) through (nodes, values); values are P, nodes rational."""
    tot = P()
    for j, (xj, yj) in enumerate(zip(nodes, values)):
        num, dn = Fr(1), Fr(1)
        for m_, xm in enumerate(nodes):
            if m_ != j:
                num *= (x - xm)
                dn *= (xj - xm)
        tot = tot + yj * (num / dn)
    return tot


# =====================================================================================================================
# 4.  Bookkeeping
# =====================================================================================================================
RESULTS = []


def check(tag, text, ok):
    ok = bool(ok)
    RESULTS.append((tag, ok))
    print("[%s] %s ... %s" % (tag, text, "OK" if ok else "FAIL"))
    sys.stdout.flush()
    return ok


def note(text):
    print("# " + text)


S_GRID = (1.3, 2.0, 3.0, 5.7, 11.0)
K_GRID = (0.0, 0.3, -0.7)


def spectral_weights(np, H, projs, tol=1e-7):
    """Clusters of eigenvalues of a Hermitian matrix and the weight of each cluster in each projector."""
    w, V = np.linalg.eigh(H)
    out = []
    i = 0
    while i < len(w):
        j = i
        while j + 1 < len(w) and abs(w[j + 1] - w[i]) < tol:
            j += 1
        Vc = V[:, i:j + 1]
        Pi = Vc @ Vc.conj().T
        out.append((float(w[i:j + 1].mean()), j - i + 1, {nm: float(np.trace(Pi @ Pm).real) / (j - i + 1) for nm, Pm in projs.items()}))
        i = j + 1
    return out


# =====================================================================================================================
# 5.  The checks
# =====================================================================================================================
def common_battery(tag, name, sites, gens, irr, order, table, kb_tools, dirs):
    """Checks shared by the triangle and the tetrahedron.  Returns the objects needed later."""
    np, restricted, clusters, unit, site_fn = kb_tools
    N = len(sites)
    dim = 4 * N
    Id = meye(dim)

    # ---- frames
    ok = True
    for st in sites:
        ok &= vdot(st["n"], st["n"]) == ONE and vdot(st["e"][0], st["e"][0]) == ONE and vdot(st["e"][1], st["e"][1]) == ONE
        ok &= (not vdot(st["n"], st["e"][0])) and (not vdot(st["n"], st["e"][1])) and (not vdot(st["e"][0], st["e"][1]))
        ok &= all(x == y for x, y in zip(st["e"][1], cross(st["n"], st["e"][0])))
        zc = cross(ZV, st["n"])
        ok &= all(not x for x in cross(zc, st["e"][0])) and bool(vdot(zc, st["e"][0]).to_complex().real > 0)
    dev = 0.0
    for st, d in zip(sites, dirs):
        k, p, pol, sp = site_fn(3.0, d)
        dev = max(dev, max(abs(st["n"][i].to_complex() - d[i]) for i in range(3)))
        for lam in range(2):
            dev = max(dev, max(abs(st["e"][lam][i].to_complex() - pol[lam][1 + i]) for i in range(3)))
    check(tag + "01", "%s: exact frames are orthonormal, e1 = unit(z x n), e2 = n x e1, and equal the project's site() frames (max deviation %.1e)" % (name, dev), ok and dev < TOL)

    # ---- the exact matrix against the project's code
    Nt, den = restricted_exact(sites)
    Ntk, denk = restricted_exact(sites, with_ka=True)
    worst = 0.0
    for s in S_GRID:
        r = math.sqrt(s)
        for kap in K_GRID:
            Hp = restricted(s, dirs, kappa=kap)
            worst = max(worst, abs(Hp - to_np(Ntk, r, kap) / denk.to_complex(r, kap)).max())
            if kap == 0.0:
                worst = max(worst, abs(Hp - to_np(Nt, r) / den.to_complex(r)).max())
    check(tag + "02", "%s: my exact H = Nt/den agrees with the project's restricted() at s in %s, kappa in %s (max |difference| = %.1e, double precision)"
          % (name, S_GRID, K_GRID, worst), worst < TOL)
    check(tag + "03", "%s: H is Hermitian for all s and kappa (Nt^+ = Nt as polynomials in r, ka; den real), and Nt(ka=0) = 16 r^2 Nt0"
          % name, meq(mdag(Nt), Nt) and meq(mdag(Ntk), Ntk) and den == den.conj() and denk == 16 * R * R * den
          and all(Ntk[i][j].coeff_ka(0) == 16 * R * R * Nt[i][j] for i in range(dim) for j in range(dim)))
    check(tag + "04", "%s [K0]: every forward (on-site) 4x4 block equals 2 x identity for all s at kappa = 0 (polynomial identity Nt_aa = 2 den 1)"
          % name, all(Nt[4 * a + i][4 * a + j] == (2 * den if i == j else ZERO) for a in range(N) for i in range(4) for j in range(4)))

    # Thomson limit r -> 1: Nt and den both vanish at r = 1; H(1) = [Nt/(r-1)](1) / [den/(r-1)](1)
    d1 = kinv(den.div_rm1().subs_r(ONE))
    H1 = [[x.div_rm1().subs_r(ONE) * d1 for x in row] for row in Nt]
    ok = all(H1[4 * b + 2 * sf + lf][4 * a + 2 * si + li] == (2 * vdot(sites[b]["e"][lf], sites[a]["e"][li]) if sf == si else ZERO)
             for a in range(N) for b in range(N) for si in range(2) for sf in range(2) for li in range(2) for lf in range(2))
    check(tag + "04b", "%s: Thomson limit s -> 1 of my matrix (exact, Nt and den divided by r - 1): H = 2 (e_b . e_a) delta(spin', spin), i.e. T = 2 eps'.eps"
          % name, ok)

    # ---- generators
    ok = all(lift_ok(x) for x in gens.values())
    for g, U in gens.values():
        imgs = []
        for st in sites:
            gn = mvec(g, st["n"])
            imgs.append([j for j in range(N) if all(x == y for x, y in zip(sites[j]["n"], gn))])
        ok &= all(len(i) == 1 for i in imgs) and sorted(i[0] for i in imgs) == list(range(N))
    check(tag + "05", "%s: generators %s: g orthogonal, U in SU(2), U sigma_k U^+ = sum_j (det(g) g)_jk sigma_j, and g permutes the %d directions"
          % (name, "/".join(gens), N), ok)
    Dg = {nm: rep_matrix(g, U, sites) for nm, (g, U) in gens.items()}
    check(tag + "06", "%s: the %dx%d matrices D(generator) are unitary (exact D D^+ = 1)" % (name, dim, dim),
          all(meq(mmul(D, mdag(D)), Id) for D in Dg.values()))
    check(tag + "07", "%s: [D(generator), H] = 0 for all s at kappa = 0 (exact: D Nt0 - Nt0 D = 0 as polynomials in r)" % name,
          all(miszero(comm(D, Nt)) for D in Dg.values()))
    check(tag + "08", "%s: [D(generator), H] = 0 for all s and all kappa (exact: polynomials in r and ka)" % name,
          all(miszero(comm(D, Ntk)) for D in Dg.values()))
    g3, U3 = gens["C3"]
    bad1 = rep_matrix(g3, meye(2), sites)                    # the turn without the spin rotation
    bad2 = rep_matrix(g3, mdag(U3), sites)                   # the turn with the spin rotated the wrong way
    Hs = restricted(3.0, dirs)
    nb = [float(abs(to_np(Db) @ Hs - Hs @ to_np(Db)).max()) for Db in (bad1, bad2)]
    check(tag + "08b", "%s, negative control: the turn C3 WITHOUT the spin rotation, or with the spin rotated the wrong way, does not commute with H (exact: commutators non-zero; with the project's H(s=3): max |[D, H]| = %.3f, %.3f)"
          % (name, nb[0], nb[1]), (not miszero(comm(bad1, Nt))) and (not miszero(comm(bad2, Nt))) and min(nb) > 1e-3)
    worst = 0.0
    Dn = {nm: to_np(D) for nm, D in Dg.items()}
    for s in S_GRID:
        for kap in K_GRID:
            Hp = restricted(s, dirs, kappa=kap)
            for D in Dn.values():
                worst = max(worst, abs(D @ Hp - Hp @ D).max())
    check(tag + "09", "%s: each generator commutes with the PROJECT's restricted(s, dirs, kappa) at s in %s, kappa in %s (max |[D, H]| = %.1e, double precision)"
          % (name, S_GRID, K_GRID, worst), worst < TOL)

    # ---- the double group
    G = closure(list(gens.values()))
    cls = classes(G)
    Ds = [rep_matrix(g, U, sites) for g, U in G]
    keyidx = {gkey(x): i for i, x in enumerate(G)}
    minus = keyidx[gkey((meye(3), mscale(meye(2), -1)))] if gkey((meye(3), mscale(meye(2), -1))) in keyidx else None
    check(tag + "10", "%s: the generators close into a double group of order %d with %d classes; it contains (1, -1) and D(1, -1) = -identity"
          % (name, len(G), len(cls)), len(G) == order and len(cls) == len(table) and minus is not None and meq(Ds[minus], mscale(Id, -1)))
    ok = True
    for i, x in enumerate(G):
        for j, y in enumerate(G):
            if not meq(mmul(Ds[i], Ds[j]), Ds[keyidx[gkey(gmul(x, y))]]):
                ok = False
    check(tag + "11", "%s: D is a representation: D(x) D(y) = D(xy) for all %d pairs of elements (each D built from the definition, exact)"
          % (name, len(G) ** 2), ok)
    check(tag + "12", "%s: all %d matrices D(x) are unitary and commute with H for all s and kappa (exact)" % (name, len(G)),
          all(meq(mmul(D, mdag(D)), Id) and miszero(comm(D, Ntk)) for D in Ds))

    # ---- characters
    chi = [mtr(D) for D in Ds]
    got = sorted(((len(c), fmt(det3(G[c[0]][0])), fmt(tr2(G[c[0]][1]))) + tuple(fmt(f(*G[c[0]])) for (d, f) in irr.values()) + (fmt(chi[c[0]]),)) for c in cls)
    want = sorted(tuple(row[1:]) for row in table)
    class_fn = all(len({(fmt(chi[i]),) + tuple(fmt(f(*G[i])) for (d, f) in irr.values()) for i in c}) == 1 for c in cls)
    note("%s: classes of the double group (label: size, det g, tr U | %s | character of the %d-dim representation)" % (name, ", ".join(irr), dim))
    lab = {tuple(row[1:]): row[0] for row in table}
    for row in sorted(got, key=lambda t: [tuple(r[1:]) for r in table].index(t) if t in lab else 99):
        note("   %-22s size %2d, det g = %2s, tr U = %4s | %s | %s" % (lab.get(row, "?"), row[0], row[1], row[2], ", ".join("%4s" % x for x in row[3:-1]), row[-1]))
    check(tag + "13", "%s: classes (size, det g, tr U), the characters of %s and of the %d-dim representation equal the expected table"
          % (name, "/".join(irr), dim), got == want and class_fn)
    n = len(G)
    ok = True
    for a, (da, fa) in irr.items():
        for b, (db, fb) in irr.items():
            ip = sum((fa(*x).conj() * fb(*x) for x in G), ZERO) / n
            ok &= (ip == (ONE if a == b else ZERO))
    dsum = sum(d * d for d, f in irr.values())
    check(tag + "14", "%s: the characters of %s are orthonormal, so these are irreducible and inequivalent; sum of dim^2 = %d = |G*|/2, so they are ALL spinor irreps"
          % (name, "/".join(irr), dsum), ok and 2 * dsum == n)
    mult = {a: sum((fa(*x).conj() * c for x, c in zip(G, chi)), ZERO) / n for a, (da, fa) in irr.items()}
    commutant = sum((c.conj() * c for c in chi), ZERO) / n
    # independent numerical count: dimension of the space of matrices commuting with the generators (SVD)
    rows_ = []
    for D in Dn.values():
        rows_.append(np.kron(D, np.eye(dim)) - np.kron(np.eye(dim), D.T))      # vec(D X - X D), row-major vec
    sv = np.linalg.svd(np.vstack(rows_), compute_uv=False)
    ncomm = int(sum(1 for x in sv if x < 1e-9)) + (dim * dim - len(sv))
    check(tag + "14a", "%s: independent numerical count (SVD): the matrices commuting with the three generators form a space of dimension %d = sum of (multiplicity)^2 = %s from the characters"
          % (name, ncomm, fmt(commutant)), C(ncomm) == commutant)
    # the twist Omega = sum over sites of (sigma . n_a) (x) 1_pol  (a pseudoscalar: commutes with turns, anticommutes with reflections)
    Om = mzero(dim)
    for a, st in enumerate(sites):
        sn = sigdot(st["n"])
        for i in range(2):
            for j in range(2):
                for l in range(2):
                    Om[4 * a + 2 * i + l][4 * a + 2 * j + l] = sn[i][j]
    ok = meq(mmul(Om, Om), Id) and meq(mdag(Om), Om)
    ok &= all(meq(mmul(Om, D), mscale(mmul(D, Om), det3(x[0]))) for x, D in zip(G, Ds))
    Nneg = [[x.subs_r(-R) for x in row] for row in Ntk]
    ok &= (denk.subs_r(-R) == -denk) and meq(Nneg, mscale(mmul(Om, mmul(Ntk, Om)), -1))
    check(tag + "14b", "%s, duality sqrt(s) -> -sqrt(s) (exact, all s and kappa): H(-r) = Omega H(r) Omega with Omega = sum_a (sigma.n_a) x 1_pol, Omega^2 = 1, Omega D(g) = det(g) D(g) Omega - so Omega exchanges the even and the odd spinor types and their levels are the two branches +-sqrt(s) of one function"
          % name, ok)
    return dict(Nt=Nt, den=den, Ntk=Ntk, denk=denk, Dg=Dg, G=G, Ds=Ds, cls=cls, chi=chi, mult=mult, commutant=commutant, keyidx=keyidx, H1=H1, Om=Om)


def frame_battery(tag, name, base, G, irr, Nt, den, Ds, Pr, variants):
    ok_all = True
    for iv, (vn, sv) in enumerate(variants.items()):
        Nt2, den2 = restricted_exact(sv)
        Ds2 = [rep_matrix(g, U, sv) for g, U in G]
        Pr2 = projectors(G, Ds2, irr)
        W = basis_change(base, sv)
        okW = meq(mmul(mdag(W), W), meye(len(W)))
        okH = meq(mmul(mdag(W), mmul(Nt, W)), Nt2) and den2 == den
        okD = all(meq(mmul(mdag(W), mmul(D, W)), D2) for D, D2 in zip(Ds, Ds2))
        okC = all(miszero(comm(D2, Nt2)) for D2 in Ds2[:8])
        okM = all(mtr(Pr[a]) == mtr(Pr2[a]) and mtrprod(Pr[a], Nt) == mtrprod(Pr2[a], Nt2) for a in irr)
        changed = (not meq(Nt, Nt2)) and (not meq(Ds[1], Ds2[1]) or not meq(Ds[2], Ds2[2]))
        ok = okW and okH and okD and okC and okM and changed
        ok_all &= ok
        check(tag + "abcdefgh"[iv], "%s, other local bases '%s': matrix and D(x) rebuilt from the definitions; they differ from the originals, H' = W^+ H W, D'(x) = W^+ D(x) W, and tr(P H), tr(P) per type are identical polynomials in r"
              % (name, vn), ok)
    return ok_all


def main():
    dump = "--dump" in sys.argv
    sys.path.insert(0, SNAP)
    import numpy as np
    import koide_bridges as kb
    kb_tools = kb._ring_tools()
    np_, restricted, clusters, unit, site_fn = kb_tools
    _, g0n, IDn, slashn, minkn, spinorn = kb._dirac_tools()
    s = R * R

    # ------------------------------------------------------------------------------------------------ engine
    note("=== 0. Engine and conventions")
    z = C(Fr(2, 3)) + I1 * 5 - S2 * Fr(1, 7) + S3 * 4 + S6 * I1 * Fr(3, 2)
    check("E01", "field K = Q(i, sqrt2, sqrt3): i^2 = -1, sqrt2^2 = 2, sqrt3^2 = 3, sqrt2 sqrt3 = sqrt6, z z^-1 = 1 for a generic z, float values consistent",
          I1 * I1 == -ONE and S2 * S2 == C(2) and S3 * S3 == C(3) and S2 * S3 == S6 and z * kinv(z) == ONE
          and abs((z * z).to_complex() - z.to_complex() ** 2) < 1e-9)
    ok = True
    gam4 = [G0] + GAM
    metric = [1, -1, -1, -1]
    for mu in range(4):
        for nu in range(4):
            ac = madd(mmul(gam4[mu], gam4[nu]), mmul(gam4[nu], gam4[mu]))
            ok &= meq(ac, mscale(ID4, 2 * metric[mu] if mu == nu else 0))
    check("E02", "Dirac matrices: {gamma^mu, gamma^nu} = 2 g^{mu nu} (exact, Dirac representation)", ok)
    # spinor transformation laws, with the project's own spinor(): S(R) u(p, chi) = u(Rp, U chi), gamma0 u(p, chi) = u(-p, chi)
    rng = random.Random(7)
    worst = 0.0
    allgens = list(D3h_gens().values()) + list(Td_gens().values())
    for _ in range(5):
        pv = [rng.uniform(-2, 2) for _ in range(3)]
        E = math.sqrt(1 + sum(x * x for x in pv))
        u = [spinorn((E, pv[0], pv[1], pv[2]), up) for up in (True, False)]
        for up in (0, 1):
            pm = (E, -pv[0], -pv[1], -pv[2])
            worst = max(worst, abs(g0n @ u[up] - spinorn(pm, up == 0)).max())
        for g, U in allgens:
            gn, Un = to_np(g).real, to_np(U)
            Rn = np.linalg.det(gn) * gn
            Rp = Rn @ np.array(pv)
            un = [spinorn((E, Rp[0], Rp[1], Rp[2]), up) for up in (True, False)]
            Sm = np.kron(np.eye(2), Un)
            for sp in range(2):
                worst = max(worst, abs(Sm @ u[sp] - (Un[0, sp] * un[0] + Un[1, sp] * un[1])).max())
    check("E03", "project spinors: diag(U, U) u(p, chi) = u(Rp, U chi) for the six generator lifts and gamma0 u(p, chi) = +u(-p, chi), five random momenta (max deviation %.1e)"
          % worst, worst < TOL)

    # ------------------------------------------------------------------------------------------------ triangle
    note("=== 1. Triangle: three coplanar directions at 120 degrees, double group of D3h (order 24)")
    TH = 2 * math.pi / 3
    tri_dirs = [(math.cos(a), math.sin(a), 0.0) for a in (0.0, TH, 2 * TH)]
    tri = tri_sites_project()
    r3 = "√3"
    table3 = [  # label, size, det g, tr U, chi(E1/2), chi(E3/2), chi(E5/2), chi(12)
        ("E", 1, "1", "2", "2", "2", "2", "12"),
        ("Ebar", 1, "1", "-2", "-2", "-2", "-2", "-12"),
        ("2 C3", 2, "1", "1", "1", "-2", "1", "0"),
        ("2 C3 Ebar", 2, "1", "-1", "-1", "2", "-1", "0"),
        ("3 C2' + 3 C2' Ebar", 6, "1", "0", "0", "0", "0", "0"),
        ("sigma_h + sigma_h Ebar", 2, "-1", "0", "0", "0", "0", "0"),
        ("2 S3", 2, "-1", r3, r3, "0", "-" + r3, "0"),
        ("2 S3 Ebar", 2, "-1", "-" + r3, "-" + r3, "0", r3, "0"),
        ("3 sigma_v + 3 sigma_v Ebar", 6, "-1", "0", "0", "0", "0", "0"),
    ]
    T = common_battery("T", "triangle", tri, D3h_gens(), IRR_D3H, 24, table3, kb_tools, tri_dirs)
    Nt, den, Ntk, denk, Dg, G, Ds = T["Nt"], T["den"], T["Ntk"], T["denk"], T["Dg"], T["G"], T["Ds"]
    Id = meye(12)
    check("T15", "triangle: relations D(C3)^3 = D(C2')^2 = D(sigma_h)^2 = -1 (a turn by 2 pi changes the sign of a one-electron state)",
          meq(mmul(Dg["C3"], mmul(Dg["C3"], Dg["C3"])), mscale(Id, -1)) and meq(mmul(Dg["C2'"], Dg["C2'"]), mscale(Id, -1))
          and meq(mmul(Dg["sigma_h"], Dg["sigma_h"]), mscale(Id, -1)))
    # explicit E3/2 matrices: entrywise cube of U (U is diagonal or antidiagonal for every element)
    cube = lambda U: [[x * x * x for x in row] for row in U]
    ok = all((not U[0][1] and not U[1][0]) or (not U[0][0] and not U[1][1]) for g, U in G)
    ok &= all(meq(mmul(cube(x[1]), cube(y[1])), cube(gmul(x, y)[1])) for x in G for y in G)
    ok &= all(tr2(cube(U)) == IRR_D3H["E3/2"][1](g, U) for g, U in G)
    check("T16", "triangle: E3/2 is a genuine representation: (g, U) -> entrywise cube of U (the states m = +-3/2) is multiplicative on all 576 pairs and has the character used", ok)
    m = T["mult"]
    check("T17", "triangle: the 12-dim representation = 2 E1/2 + 2 E3/2 + 2 E5/2 (multiplicities by characters: %s; commutant dimension sum m^2 = %s)"
          % (", ".join("%s: %s" % (a, fmt(v)) for a, v in m.items()), fmt(T["commutant"])),
          all(v == C(2) for v in m.values()) and T["commutant"] == C(12))
    Pr = projectors(G, Ds, IRR_D3H)
    ok = all(meq(mmul(Pm, Pm), Pm) and meq(mdag(Pm), Pm) and mtr(Pm) == C(4) and miszero(comm(Pm, Ntk)) for Pm in Pr.values())
    ok &= meq(madd(madd(Pr["E1/2"], Pr["E3/2"]), Pr["E5/2"]), Id)
    ok &= miszero(mmul(Pr["E1/2"], Pr["E3/2"])) and miszero(mmul(Pr["E1/2"], Pr["E5/2"])) and miszero(mmul(Pr["E3/2"], Pr["E5/2"]))
    check("T18", "triangle: isotypic projectors P = (d/|G|) sum conj(chi) D: P^2 = P = P^+, mutually orthogonal, sum = 1, trace 4 each, [P, H] = 0 for all s, kappa (exact)", ok)
    # means for all s
    tp = {a: mtrprod(Pr[a], Nt) for a in Pr}          # = 4 den mean
    ok = (tp["E1/2"] * 2 * R * (s + 3) == 4 * den * 9 * (R - 1) * (s + 1)
          and tp["E5/2"] * 2 * R * (s + 3) == 4 * den * 9 * (R + 1) * (s + 1)
          and tp["E3/2"] * (s + 3) == 4 * den * (-3) * (s - 3))
    check("T19", "triangle: means Tr(P H)/Tr(P) for ALL s (r = sqrt s): E1/2: 9(r-1)(r^2+1)/(2r(r^2+3)), E3/2: -3(r^2-3)/(r^2+3), E5/2: 9(r+1)(r^2+1)/(2r(r^2+3)) (exact polynomial identities)", ok)
    at3 = {a: tp[a].subs_r(S3) * kinv(4 * den.subs_r(S3)) for a in Pr}
    check("T20", "triangle at s = 3 (r = sqrt3, exact in K): means E1/2 = %s, E3/2 = %s, E5/2 = %s; expected 3 - sqrt3, 0, 3 + sqrt3"
          % (fmt(at3["E1/2"]), fmt(at3["E3/2"]), fmt(at3["E5/2"])), at3["E1/2"] == 3 - S3 and at3["E3/2"] == ZERO and at3["E5/2"] == 3 + S3)
    # anchor of the labels: Thomson states
    H1 = T["H1"]
    th = {a: mtrprod(Pr[a], H1) / 4 for a in Pr}
    vz = [ZERO] * 12                                    # (three normal-polarised photons in phase) x (spin up), unnormalised
    for a in range(3):
        vz[4 * a + 1] = ONE
    ok = (th["E1/2"] == ZERO and th["E3/2"] == C(Fr(3, 2)) and th["E5/2"] == C(Fr(9, 2))
          and all(x == y for x, y in zip(mvec(Pr["E5/2"], vz), vz)) and all(x == 6 * y for x, y in zip(mvec(H1, vz), vz)))
    check("T20b", "triangle, anchor of the labels at threshold (exact): means E1/2, E3/2, E5/2 -> 0, 3/2, 9/2; the state (normal-polarised photons in phase) x (spin up) has level 6 and lies in E5/2 = (polar vector z) x (even spinor) = odd spinor", ok)
    # numerical: project's matrix, eigen-clusters and their types
    Pn = {a: to_np(Pm) for a, Pm in Pr.items()}
    H3 = restricted(3.0, tri_dirs)
    sw = spectral_weights(np, H3, Pn)
    r2f, r3f = math.sqrt(2), math.sqrt(3)
    expect = sorted([(3 + r3f + r2f, "E5/2"), (3 + r3f - r2f, "E5/2"), (r2f, "E3/2"), (-r2f, "E3/2"), (3 - r3f + r2f, "E1/2"), (3 - r3f - r2f, "E1/2")])
    ok = len(sw) == 6
    dev = 0.0
    for (val, mlt, wts), (ev, typ) in zip(sw, expect):
        ok &= (mlt == 2) and abs(wts[typ] - 1) < 1e-9
        dev = max(dev, abs(val - ev))
    note("triangle, project's H at s = 3: " + "; ".join("%+.6f x%d -> %s" % (v, mlt, max(w, key=w.get)) for v, mlt, w in sw))
    check("T21", "triangle, PROJECT's matrix at s = 3 (numerical): six two-fold levels 3+sqrt3+-sqrt2 (E5/2), +-sqrt2 (E3/2), 3-sqrt3+-sqrt2 (E1/2); each eigenspace lies in one type (max level deviation %.1e)"
          % dev, ok and dev < 1e-10)
    xS3 = gmul(D3h_gens()["sigma_h"], D3h_gens()["C3"])               # rotoreflection, lift U = (-i sigma_z) exp(-i pi sigma_z/3)
    DS3 = to_np(mmul(Dg["sigma_h"], Dg["C3"]))
    trU = tr2(xS3[1]).to_complex().real                                # = -sqrt3: character of the even spinor on this element
    wv, Vv = np.linalg.eigh(H3)
    got = []
    for i in range(0, 12, 2):
        Vc = Vv[:, i:i + 2]
        got.append((float(wv[i:i + 2].mean()), float(np.trace(Vc.conj().T @ DS3 @ Vc).real)))
    want = {"E1/2": trU, "E3/2": 0.0, "E5/2": -trU}
    dev = max(abs(c_ - want[typ]) for (val, c_), (ev, typ) in zip(got, expect))
    check("T21b", "triangle, direct test without projectors: the character of the rotoreflection S3 = sigma_h C3 (lift with tr U = -sqrt3) on the six eigen-doublets of the PROJECT's H(s=3) is tr U for 3-sqrt3+-sqrt2, 0 for +-sqrt2, -tr U for 3+sqrt3+-sqrt2 (max deviation %.1e)"
          % dev, dev < 1e-9 and abs(trU + r3f) < 1e-12)
    worst = 0.0
    for sv in S_GRID:
        r = math.sqrt(sv)
        Hp = restricted(sv, tri_dirs)
        ex = {"E1/2": 9 * (r - 1) * (sv + 1) / (2 * r * (sv + 3)), "E3/2": -3 * (sv - 3) / (sv + 3), "E5/2": 9 * (r + 1) * (sv + 1) / (2 * r * (sv + 3))}
        for a in Pn:
            worst = max(worst, abs(np.trace(Pn[a] @ Hp) / 4 - ex[a]))
    check("T22", "triangle: Tr(P H)/Tr(P) computed from the PROJECT's matrix at s in %s equals the closed forms of T19 (max deviation %.1e)" % (S_GRID, worst), worst < TOL)
    # K1 exact: second moments
    N2 = mmul(Nt, Nt)
    ok = True
    varform = {"E1/2": (9 * (R - 1) ** 2 * ((R + 1) ** 2 * (R + 3) ** 2 + 4 * s), 4 * s * (s + 3) ** 2),
               "E3/2": (9 * ((s - 1) ** 2 + 4), (s + 3) ** 2),
               "E5/2": (9 * (R + 1) ** 2 * ((R - 1) ** 2 * (R - 3) ** 2 + 4 * s), 4 * s * (s + 3) ** 2)}
    okv = True
    for a in Pr:
        p2 = mtrprod(Pr[a], N2)                        # = den^2 Tr(P H^2)
        varn = 4 * p2 - tp[a] * tp[a]                  # = 16 den^2 (Tr(P H^2)/4 - mean^2)
        ok &= (varn.subs_r(S3) == 2 * 16 * (den * den).subs_r(S3))
        okv &= (varn * varform[a][1] == 16 * den * den * varform[a][0])
    check("T23", "triangle [K1], exact at s = 3: in each type Tr(P H^2)/4 - mean^2 = 2, so (H = M x 1_2 on a type, M 2x2) the levels are mean +- sqrt2, each twice: 3+sqrt3+-sqrt2, +-sqrt2, 3-sqrt3+-sqrt2", ok)
    check("T24", "triangle, all s (by-product): half-splitting^2 = 9[(s-1)^2+4]/(s+3)^2 for E3/2 and 9(r-+1)^2[(r+-1)^2(r+-3)^2+4r^2]/(4r^2(r^2+3)^2) for E1/2 (upper signs) and E5/2 (exact)", okv)

    vdiff = (9 * (R - 1) ** 2 * ((R + 1) ** 2 * (R + 3) ** 2 + 4 * s) - 9 * (R + 1) ** 2 * ((R - 1) ** 2 * (R - 3) ** 2 + 4 * s)) * R == 4 * s * 9 * (3 * s - 1) * (s - 3)
    v32 = 9 * ((s - 1) ** 2 + 4) - 2 * (s + 3) ** 2 == (7 * s - 9) * (s - 3)
    check("T24b", "triangle (by-product): splitting^2(E1/2) - splitting^2(E5/2) = 9(3s-1)(s-3)/(sqrt(s)(s+3)^2) and splitting^2(E3/2) - 2 = (7s-9)(s-3)/(s+3)^2: the three half-splittings coincide (= sqrt2) only at s = 3 for s > 1; D3h does not force this", vdiff and v32)
    # ---- the project's labelling: parity block and angular momentum J
    D3, Dh, D2 = Dg["C3"], Dg["sigma_h"], Dg["C2'"]
    w = (ONE + I1 * S3) * H_                                         # e^{+i pi/3}
    okg = all(D3[4 * ((a + 1) % 3) + 2 * sp + pl][4 * a + 2 * sp + pl] == (w.conj() if sp == 0 else w) for a in range(3) for sp in range(2) for pl in range(2))
    okg &= sum(1 for row in D3 for x in row if x) == 12
    gproj = np.zeros((12, 12), dtype=complex)                        # the matrix g of the project (tetra_ring, G0)
    for a in range(3):
        for sp in range(2):
            for pl in range(2):
                gproj[4 * ((a + 1) % 3) + 2 * sp + pl, 4 * a + 2 * sp + pl] = cmath.exp((-1j if sp == 0 else 1j) * TH / 2)
    devg = abs(to_np(D3) - gproj).max()
    check("T25", "triangle: D(C3) is exactly the project's turn g: site a -> a+1 with the spin phases e^{-+i 60 deg} and unchanged polarisation index (max deviation from the project's matrix %.1e)"
          % devg, okg and devg < TOL)
    blk1 = [i for i in range(12) if i % 4 in (1, 2)]
    okh = all((Dh[i][j] == ((I1 if i in blk1 else -I1) if i == j else ZERO)) for i in range(12) for j in range(12))
    check("T26", "triangle: D(sigma_h) is diagonal: +i on the block {spin up & normal, spin down & in-plane} (project's block 1), -i on the other block", okh)
    Pb = {1: mscale(msub(Id, mscale(Dh, I1)), H_), 2: mscale(madd(Id, mscale(Dh, I1)), H_)}
    D3sq = mmul(D3, D3)
    lamJ = {"+1/2": w.conj(), "3/2": -ONE, "-1/2": w}                # eigenvalue e^{-i J 120 deg} of the turn
    PJ = {}
    for J, lam in lamJ.items():
        li = lam.conj()                                              # lam^-1
        PJ[J] = mscale(madd(madd(Id, mscale(D3, li)), mscale(D3sq, li * li)), Fr(1, 3))
    PbJ = {(b, J): mmul(PJ[J], Pb[b]) for b in (1, 2) for J in lamJ}
    ok = all(meq(mmul(Q, Q), Q) and meq(mdag(Q), Q) and mtr(Q) == C(2) and miszero(comm(Q, Ntk)) for Q in PbJ.values())
    tot = mzero(12)
    for Q in PbJ.values():
        tot = madd(tot, Q)
    ok &= meq(tot, Id)
    check("T27", "triangle: the six projectors P(block, J) built from D(sigma_h) and D(C3) (J = +1/2, 3/2, -1/2: eigenvalue e^{-i J 120 deg}) are orthogonal projectors of trace 2, sum to 1 and commute with H", ok)
    ok = (meq(Pr["E5/2"], madd(PbJ[1, "+1/2"], PbJ[2, "-1/2"])) and meq(Pr["E3/2"], madd(PbJ[1, "3/2"], PbJ[2, "3/2"]))
          and meq(Pr["E1/2"], madd(PbJ[1, "-1/2"], PbJ[2, "+1/2"])))
    check("T28", "triangle, DICTIONARY (exact): P(E5/2) = P(block 1, J=+1/2) + P(block 2, J=-1/2);  P(E3/2) = P(1, 3/2) + P(2, 3/2);  P(E1/2) = P(1, -1/2) + P(2, +1/2)", ok)
    D2d = mdag(D2)
    flipJ = {"+1/2": "-1/2", "3/2": "3/2", "-1/2": "+1/2"}
    ok = all(meq(mmul(D2, mmul(PbJ[1, J], D2d)), PbJ[2, flipJ[J]]) for J in lamJ)
    check("T29", "triangle: the in-plane turn C2' maps (block 1, J) onto (block 2, -J): D(C2') P(1, J) D(C2')^+ = P(2, -J) (exact) - this pairs the six labels into the three irreps", ok)
    mb = {k: mtrprod(Q, Nt).subs_r(S3) * kinv(2 * den.subs_r(S3)) for k, Q in PbJ.items()}
    note("triangle at s = 3, means per (block, J): " + "; ".join("block %d, J=%s: %s" % (b, J, fmt(v)) for (b, J), v in mb.items()))
    ok = (mb[1, "+1/2"] == 3 + S3 and mb[1, "3/2"] == ZERO and mb[1, "-1/2"] == 3 - S3
          and mb[2, "+1/2"] == 3 - S3 and mb[2, "3/2"] == ZERO and mb[2, "-1/2"] == 3 + S3)
    check("T30", "triangle at s = 3 (exact): block 1: J = +1/2, 3/2, -1/2 -> 3+sqrt3, 0, 3-sqrt3 (the project's statement); block 2: -> 3-sqrt3, 0, 3+sqrt3 (J = +-1/2 interchanged)", ok)
    # the project's own procedure, numerically
    worst = 0.0
    for blk, exp_ in (((1, 2), (3 + r3f, 0.0, 3 - r3f)), ((0, 3), (3 - r3f, 0.0, 3 + r3f))):
        Pbn = np.diag([1.0 if (i % 4) in blk else 0.0 for i in range(12)])
        for J, e_ in zip((0.5, 1.5, -0.5), exp_):
            lam = cmath.exp(-1j * J * TH)
            PJn = sum(lam ** (-k) * np.linalg.matrix_power(gproj, k) for k in range(3)) / 3
            Prn = PJn @ Pbn
            worst = max(worst, abs((np.trace(Prn @ H3) / np.trace(Prn)).real - e_))
    check("T31", "triangle: the PROJECT's procedure (its g, its block projector, its H at s = 3) gives the same six means (max deviation %.1e)" % worst, worst < TOL)

    # ---- other local bases
    VX = [[S2 * H_, S2 * H_], [S2 * H_, -S2 * H_]]                    # columns: spin along +x, -x
    VY = [[S2 * H_, S2 * H_], [I1 * S2 * H_, -I1 * S2 * H_]]          # spin along +y, -y
    VQ = [quat(1, 2, 2, 4), quat(2, 3, 6, 0), quat(1, 1, 1, 1), quat(4, -2, 5, 2)]
    rots = [(Fr(3, 5), Fr(4, 5)), (Fr(5, 13), Fr(12, 13)), (Fr(-8, 17), Fr(15, 17)), (Fr(20, 29), Fr(-21, 29))]
    rnd = random.Random(2026)

    def random_sites(base):
        spins, rr = [], []
        for _ in base:
            while True:
                q = [rnd.randint(-4, 4) for _ in range(4)]
                n2 = sum(x * x for x in q)
                if n2 and math.isqrt(n2) ** 2 == n2:
                    break
            spins.append(quat(*q))
            t = Fr(rnd.randint(-9, 9), rnd.randint(1, 9))
            rr.append(((1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)))
        return alt_sites(base, spins, rr, flip=[rnd.randint(0, 1) for _ in base], swap=[rnd.randint(0, 1) for _ in base])

    def variants(base):
        return {
            "A: spin quantised along x, frames rotated about n": alt_sites(base, [VX], rots),
            "B: spin quantised along y, frames rotated, e2 reversed on odd sites": alt_sites(base, [VY], rots[::-1], flip=[0, 1]),
            "C: generic global spin axis, e1 and e2 interchanged on some sites": alt_sites(base, [VQ[0]], rots, swap=[1, 0, 0]),
            "D: different spin axes and frames at every site": alt_sites(base, VQ, rots, flip=[1, 0, 0], swap=[0, 0, 1]),
            "E: random rational frames and spin axes (seed 2026)": random_sites(base),
            "F: second random draw": random_sites(base),
        }
    frame_battery("T32", "triangle", tri, G, IRR_D3H, Nt, den, Ds, Pr, variants(tri))
    # intrinsic parity
    Ds_m = [rep_matrix(g, U, tri, eta=-1) for g, U in G]
    Pr_m = projectors(G, Ds_m, IRR_D3H)
    check("T33", "triangle, convention: with the opposite intrinsic parity of the electron (eta = -1) the projectors of E1/2 and E5/2 are interchanged, E3/2 is unchanged",
          meq(Pr_m["E1/2"], Pr["E5/2"]) and meq(Pr_m["E5/2"], Pr["E1/2"]) and meq(Pr_m["E3/2"], Pr["E3/2"]))

    Om = T["Om"]
    check("T33b", "triangle: Omega P(E1/2) Omega = P(E5/2) and Omega P(E3/2) Omega = P(E3/2) (exact) - hence mean(E5/2)(r) = mean(E1/2)(-r), and the E3/2 levels depend on s only",
          meq(mmul(Om, mmul(Pr["E1/2"], Om)), Pr["E5/2"]) and meq(mmul(Om, mmul(Pr["E3/2"], Om)), Pr["E3/2"])
          and tp["E5/2"].subs_r(-R) * den == tp["E1/2"] * den.subs_r(-R))
    # ---- by-products for the triangle: symbol at 120 degrees, ring formula, kappa
    X = (w * Nt[5][1] + w.conj() * Nt[6][2]) * H_                    # t(120) den, link site 0 -> site 1, block 1
    claimK3 = R * (5 * s - 3) + 3 * I1 * S3 * (s + 1)                # t = claim/(2 r (s + 3))
    check("T34", "triangle [K3], all s: t(120 deg) = Tr[diag(e^{i60}, e^{-i60}) T_block(0 -> 120)]/2 = (5s-3)/(2(s+3)) + i 3 sqrt3 (s+1)/(2 sqrt(s) (s+3)) (exact polynomial identity)",
          X * 2 * R * (s + 3) == claimK3 * den)
    Xc = X.conj()
    ok = (tp["E5/2"] == 4 * (2 * den + X * w.conj() + Xc * w) and tp["E3/2"] == 4 * (2 * den - X - Xc) and tp["E1/2"] == 4 * (2 * den + X * w + Xc * w.conj()))
    check("T35", "triangle, all s: the type means are the ring sums 2 + 2 Re[t(120) e^{-i phi}], phi = 60 deg (E5/2: J=+1/2), 180 deg (E3/2), 300 deg (E1/2: J=-1/2) (exact)", ok)
    tk = {a: mtrprod(Pr[a], Ntk) for a in Pr}                        # = 4 denk mean(kappa)
    e_ = -KA - KA * KA * H_                                          # e = (1 - (1 + ka)^2)/2
    ok = all(v.deg_ka() == 2 and v.coeff_ka(1) == 2 * v.coeff_ka(2) for v in tk.values())
    check("T36", "triangle [H3 at u = 120 deg], all s: each type mean is c0(s) + c2(s)[(1+kappa)^2 - 1], i.e. depends on kappa through (1+kappa)^2 only (exact: coefficient of ka = 2 x coefficient of ka^2)", ok)
    ok = (tk["E1/2"] * 2 * R * (s + 3) == 4 * denk * (9 * (R - 1) * (s + 1) - 3 * R * (R + 1) * (s - 1) * e_)
          and tk["E5/2"] * 2 * R * (s + 3) == 4 * denk * (9 * (R + 1) * (s + 1) + 3 * R * (R - 1) * (s - 1) * e_)
          and tk["E3/2"] * (s + 3) == 4 * denk * (3 * (3 - s) + 3 * (s - 1) * e_))
    check("T37", "triangle with kappa, all s (by-product), e = (1-(1+kappa)^2)/2: E3/2 = 3[(3-s)+(s-1)e]/(s+3); E1/2, E5/2 = [9(r-+1)(r^2+1) -+ 3r(r+-1)(r^2-1)e]/(2r(r^2+3)) (exact in r and ka)", ok)
    k3 = {a: tk[a].subs_r(S3) * kinv(4 * denk.subs_r(S3)) for a in Pr}
    ok = (k3["E5/2"] == 3 + S3 + e_ * (S3 - 1) * H_ and k3["E3/2"] == e_ and k3["E1/2"] == 3 - S3 - e_ * (S3 + 1) * H_)
    check("T38", "triangle [K6], exact at s = 3 for all kappa: means 3+sqrt3+e(sqrt3-1)/2 (J=+1/2), e (J=3/2), 3-sqrt3-e(sqrt3+1)/2 (J=-1/2), e = (1-(1+kappa)^2)/2", ok)
    Xk = ((w * Ntk[5][1] + w.conj() * Ntk[6][2]) * H_).subs_r(S3)
    X0k = ((Ntk[1][1] + Ntk[2][2]) * H_)
    ok = (Xk == (1 + I1) * (1 + I1 * e_ * H_) * denk.subs_r(S3)) and (X0k == 2 * denk)
    check("T39", "triangle [K6]: t(120 deg; s=3, kappa) = (1+i)(1 + i e/2) exactly, and the on-site half-trace t(0; s, kappa) = 2 for all s and kappa", ok)
    worst = 0.0
    for sv in S_GRID:
        r = math.sqrt(sv)
        for kap in K_GRID:
            Hp = restricted(sv, tri_dirs, kappa=kap)
            ef = (1 - (1 + kap) ** 2) / 2
            ex = {"E3/2": 3 * ((3 - sv) + (sv - 1) * ef) / (sv + 3),
                  "E1/2": (9 * (r - 1) * (sv + 1) - 3 * r * (r + 1) * (sv - 1) * ef) / (2 * r * (sv + 3)),
                  "E5/2": (9 * (r + 1) * (sv + 1) + 3 * r * (r - 1) * (sv - 1) * ef) / (2 * r * (sv + 3))}
            for a in Pn:
                worst = max(worst, abs(np.trace(Pn[a] @ Hp) / 4 - ex[a]))
    check("T40", "triangle: the closed forms of T37 against Tr(P H)/Tr(P) from the PROJECT's matrix at s in %s, kappa in %s (max deviation %.1e)" % (S_GRID, K_GRID, worst), worst < TOL)

    # ------------------------------------------------------------------------------------------------ tetrahedron
    note("=== 2. Tetrahedron: four directions (1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1), double group of Td (order 48)")
    tet_dirs = [unit(v) for v in TET_V]
    tet = tet_sites_project()
    r2 = "√2"
    table4 = [  # label, size, det g, tr U, chi(G6), chi(G7), chi(G8), chi(16)
        ("E", 1, "1", "2", "2", "2", "4", "16"),
        ("Ebar", 1, "1", "-2", "-2", "-2", "-4", "-16"),
        ("8 C3", 8, "1", "1", "1", "1", "-1", "-1"),
        ("8 C3 Ebar", 8, "1", "-1", "-1", "-1", "1", "1"),
        ("3 C2 + 3 C2 Ebar", 6, "1", "0", "0", "0", "0", "0"),
        ("6 S4", 6, "-1", r2, r2, "-" + r2, "0", "0"),
        ("6 S4 Ebar", 6, "-1", "-" + r2, "-" + r2, r2, "0", "0"),
        ("6 sigma_d + 6 sigma_d Ebar", 12, "-1", "0", "0", "0", "0", "0"),
    ]
    Q = common_battery("Q", "tetrahedron", tet, Td_gens(), IRR_TD, 48, table4, kb_tools, tet_dirs)
    Nt, den, Ntk, denk, Dg, G, Ds = Q["Nt"], Q["den"], Q["Ntk"], Q["denk"], Q["Dg"], Q["G"], Q["Ds"]
    Id = meye(16)
    S4sq = mmul(Dg["S4"], Dg["S4"])
    check("Q15", "tetrahedron: relations D(C3)^3 = D(S4)^4 = D(sigma_d)^2 = -1; den = (8/3) r^3 (r^2-1)(r^2+2)",
          meq(mmul(Dg["C3"], mmul(Dg["C3"], Dg["C3"])), mscale(Id, -1)) and meq(mmul(S4sq, S4sq), mscale(Id, -1))
          and meq(mmul(Dg["sigma_d"], Dg["sigma_d"]), mscale(Id, -1)) and den == Fr(8, 3) * R ** 3 * (s - 1) * (s + 2))
    m = Q["mult"]
    check("Q17", "tetrahedron: the 16-dim representation = G6 + G7 + 3 G8 (multiplicities by characters: %s; commutant dimension sum m^2 = %s)"
          % (", ".join("%s: %s" % (a, fmt(v)) for a, v in m.items()), fmt(Q["commutant"])),
          m["G6"] == ONE and m["G7"] == ONE and m["G8"] == C(3) and Q["commutant"] == C(11))
    Pr = projectors(G, Ds, IRR_TD)
    ok = all(meq(mmul(Pm, Pm), Pm) and meq(mdag(Pm), Pm) and miszero(comm(Pm, Ntk)) for Pm in Pr.values())
    ok &= mtr(Pr["G6"]) == C(2) and mtr(Pr["G7"]) == C(2) and mtr(Pr["G8"]) == C(12)
    ok &= meq(madd(madd(Pr["G6"], Pr["G7"]), Pr["G8"]), Id)
    ok &= miszero(mmul(Pr["G6"], Pr["G7"])) and miszero(mmul(Pr["G6"], Pr["G8"])) and miszero(mmul(Pr["G7"], Pr["G8"]))
    check("Q18", "tetrahedron: isotypic projectors: P^2 = P = P^+, mutually orthogonal, sum = 1, traces 2, 2, 12, [P, H] = 0 for all s, kappa (exact)", ok)
    tp = {a: mtrprod(Pr[a], Nt) for a in Pr}
    ok = (tp["G6"] * R * (s + 2) == 2 * den * 8 * (R ** 3 - 1) and tp["G7"] * R * (s + 2) == 2 * den * 8 * (R ** 3 + 1)
          and tp["G8"] * 3 * (s + 2) == 12 * den * 16)
    check("Q19", "tetrahedron: Tr(P H)/Tr(P) for ALL s: G6 = (8/(s+2))(s - 1/sqrt s), G7 = (8/(s+2))(s + 1/sqrt s) (these ARE the two-fold levels), mean of the three G8 levels = 16/(3(s+2)) (exact)", ok)
    at2 = {a: tp[a].subs_r(S2) * kinv(mtr(Pr[a]) * den.subs_r(S2)) for a in Pr}
    check("Q20", "tetrahedron at s = 2 (r = sqrt2, exact in K): G6 = %s, G7 = %s, mean of G8 = %s; expected 4 - sqrt2, 4 + sqrt2, 4/3"
          % (fmt(at2["G6"]), fmt(at2["G7"]), fmt(at2["G8"])), at2["G6"] == 4 - S2 and at2["G7"] == 4 + S2 and at2["G8"] == C(Fr(4, 3)))
    Pn = {a: to_np(Pm) for a, Pm in Pr.items()}
    H4 = restricted(2.0, tet_dirs)
    sw = spectral_weights(np, H4, Pn)
    expect = sorted([(-1.0, "G8", 4), (0.0, "G8", 4), (5.0, "G8", 4), (4 - r2f, "G6", 2), (4 + r2f, "G7", 2)])
    ok = len(sw) == 5
    dev = 0.0
    for (val, mlt, wts), (ev, typ, me) in zip(sw, expect):
        ok &= (mlt == me) and abs(wts[typ] - 1) < 1e-9
        dev = max(dev, abs(val - ev))
    note("tetrahedron, project's H at s = 2: " + "; ".join("%+.6f x%d -> %s" % (v, mlt, max(wt, key=wt.get)) for v, mlt, wt in sw))
    check("Q21", "tetrahedron, PROJECT's matrix at s = 2 (numerical): the doublet 4 - sqrt2 lies in G6, the doublet 4 + sqrt2 in G7, the four-fold levels -1, 0, 5 in G8 (max level deviation %.1e)"
          % dev, ok and dev < 1e-10)
    DS4 = to_np(Dg["S4"])
    trU4 = tr2(Td_gens()["S4"][1]).to_complex().real                   # = +sqrt2 for the lift used
    wv, Vv = np.linalg.eigh(H4)
    chr_ = {}
    for target in (4 - r2f, 4 + r2f):
        idx = [i for i in range(16) if abs(wv[i] - target) < 1e-8]
        Vc = Vv[:, idx]
        chr_[target] = (len(idx), float(np.trace(Vc.conj().T @ DS4 @ Vc).real))
    dev = max(abs(chr_[4 - r2f][1] - trU4), abs(chr_[4 + r2f][1] + trU4))
    check("Q21b", "tetrahedron, direct test without projectors: on the PROJECT's H(s=2) the character of S4 (lift with tr U = +sqrt2) is +sqrt2 = tr U on the doublet 4 - sqrt2 (it transforms like the electron spinor: G6) and -sqrt2 on the doublet 4 + sqrt2 (G7) (max deviation %.1e)"
          % dev, dev < 1e-9 and chr_[4 - r2f][0] == 2 and chr_[4 + r2f][0] == 2 and abs(trU4 - r2f) < 1e-12)
    worst = 0.0
    for sv in S_GRID:
        r = math.sqrt(sv)
        Hp = restricted(sv, tet_dirs)
        ex = {"G6": 8 * (sv - 1 / r) / (sv + 2), "G7": 8 * (sv + 1 / r) / (sv + 2), "G8": 16 / (3 * (sv + 2))}
        for a in Pn:
            worst = max(worst, abs(np.trace(Pn[a] @ Hp) / np.trace(Pn[a]) - ex[a]))
    check("Q22", "tetrahedron: Tr(P H)/Tr(P) from the PROJECT's matrix at s in %s equals the closed forms of Q19 (max deviation %.1e)" % (S_GRID, worst), worst < TOL)
    # Thomson limit as an anchor of the labels: H(1) = (16/3) x projector on the six states (polar vector eps) x (spin)
    rows = [[tet[a]["e"][lam][comp] for a in range(4) for lam in range(2)] for comp in range(3)]
    rows += [[cross(tet[a]["n"], tet[a]["e"][lam])[comp] for a in range(4) for lam in range(2)] for comp in range(3)]

    def outer(rr):
        Pm = mzero(8)
        for r_ in rr:
            for i in range(8):
                for j in range(8):
                    Pm[i][j] = Pm[i][j] + r_[i] * r_[j] * Fr(3, 8)
        return Pm

    def lift(Pp):
        Zm = mzero(16)
        for a in range(4):
            for l in range(2):
                for b in range(4):
                    for mm_ in range(2):
                        for sp in range(2):
                            Zm[4 * a + 2 * sp + l][4 * b + 2 * sp + mm_] = Pp[2 * a + l][2 * b + mm_]
        return Zm
    PT2, PT1 = outer(rows[:3]), outer(rows[3:])
    LT2 = lift(PT2)
    ok = meq(Q["H1"], mscale(LT2, Fr(16, 3))) and meq(mmul(LT2, LT2), LT2) and mtr(LT2) == C(6)
    ok &= mtrprod(LT2, Pr["G6"]) == ZERO and mtrprod(LT2, Pr["G7"]) == C(2) and mtrprod(LT2, Pr["G8"]) == C(4)
    check("Q23", "tetrahedron, anchor of the labels at threshold (exact): H(s=1) = (16/3) x projector on the six states (polar vector eps) x (spin); they contain G7 and one G8 and no G6 - so the doublet that tends to 16/3 is G7, the one that tends to 0 is G6",
          ok)
    # ---- other local bases
    vt = variants(tet)
    vt["G: the project's other frame rule e1 = unit(x x n), spin along z"] = tet_sites_project(use_x=True)
    frame_battery("Q32", "tetrahedron", tet, G, IRR_TD, Nt, den, Ds, Pr, vt)
    Ds_m = [rep_matrix(g, U, tet, eta=-1) for g, U in G]
    Pr_m = projectors(G, Ds_m, IRR_TD)
    check("Q33", "tetrahedron, convention: with the opposite intrinsic parity of the electron (eta = -1) the projectors of G6 and G7 are interchanged, G8 is unchanged",
          meq(Pr_m["G6"], Pr["G7"]) and meq(Pr_m["G7"], Pr["G6"]) and meq(Pr_m["G8"], Pr["G8"]))

    Om = Q["Om"]
    check("Q33b", "tetrahedron: Omega P(G6) Omega = P(G7) and Omega P(G8) Omega = P(G8) (exact) - hence level(G7)(r) = level(G6)(-r), and the four-fold levels depend on s only",
          meq(mmul(Om, mmul(Pr["G6"], Om)), Pr["G7"]) and meq(mmul(Om, mmul(Pr["G8"], Om)), Pr["G8"])
          and tp["G7"].subs_r(-R) * den == tp["G6"] * den.subs_r(-R))
    # ---- by-products for the tetrahedron: the G8 levels, the zero modes, kappa
    P8 = Pr["G8"]
    N2 = mmul(Nt, Nt)
    PN = mmul(P8, Nt)
    p1, p2, p3 = mtr(PN), mtrprod(PN, Nt), mtrprod(PN, N2)           # 4 den^k (sum of lambda^k over the three G8 levels)
    e2c = -16 * (s - 1) * (s + 3)                                    # claimed e2 (s+2)^2
    ok = (p1 * (s + 2) == 4 * den * 16 and p2 * (s + 2) ** 2 == 4 * den ** 2 * (256 - 2 * e2c)
          and p3 * (s + 2) ** 3 == 4 * den ** 3 * (4096 - 3 * 16 * e2c))
    check("Q34", "tetrahedron [K5], all s: on the G8 type H = M x 1_4 (M 3x3); power sums Tr(P8 H^k)/4, k = 1, 2, 3, equal those of -4(s-1)/(s+2), 0, 4(s+3)/(s+2) (exact) - with Q19 this derives all 16 levels", ok)
    A1 = madd(mscale(Nt, s + 2), mscale(Id, 4 * (s - 1) * den))      # (s+2) den (H - l1)
    A3 = msub(mscale(Nt, s + 2), mscale(Id, 4 * (s + 3) * den))      # (s+2) den (H - l3)
    Pi0 = mmul(P8, mmul(A1, A3))                                     # = norm x (projector on the zero level)
    norm = e2c * den * den
    ok = mtr(Pi0) == 4 * norm and meq(mmul(Pi0, Pi0), mscale(Pi0, norm)) and miszero(mmul(Nt, Pi0)) and meq(mdag(Pi0), Pi0)
    check("Q35", "tetrahedron, all s: Pi0 = P8 (H - l1)(H - l3)/(l1 l3) is a Hermitian projector of trace 4 with H Pi0 = 0: the massless level is exactly four-fold and of type G8 (exact)", ok)
    # H6: kernel of the map to (eps, khat x eps) (x) spin
    gram = [[vdot(r1, r2) for r2 in rows] for r1 in rows]
    okg = all(gram[i][j] == (C(Fr(8, 3)) if i == j else ZERO) for i in range(6) for j in range(6))
    PE = msub(meye(8), madd(PT1, PT2))
    QE, QT1, QT2 = lift(PE), mmul(P8, lift(PT1)), mmul(P8, lift(PT2))
    ok = okg and all(meq(mmul(Qm, Qm), Qm) and meq(mdag(Qm), Qm) and mtr(Qm) == C(4) and meq(mmul(P8, Qm), Qm) for Qm in (QE, QT1, QT2))
    ok &= meq(madd(madd(QE, QT1), QT2), P8)
    check("Q36", "tetrahedron: the map (16 states) -> (eps, khat x eps) x spin has rank 12 (Gram matrix (8/3) 1_6 per spin); its kernel Z is one copy of G8 (trace 4, P8 Z = Z); with the eps-part and the (khat x eps)-part it splits P8 into three copies (exact)", ok)
    NZ = mmul(Nt, QE)
    mEE = mtrprod(QE, Nt)                                            # = 4 den <H> on the kernel
    wE, wT1, wT2 = mtrprod(Pi0, QE), mtrprod(Pi0, QT1), mtrprod(Pi0, QT2)
    ok = (not miszero(NZ)) and mEE * (s + 2) == 4 * den * (-2) * (R - 1) * (R + 3)
    ok &= (wE * 2 * (s + 3) == 4 * norm * (R - 1) ** 2 and wT1 * 4 * (s + 3) == 4 * norm * (R + 3) ** 2 and wT2 * 4 * (s + 3) == 4 * norm * (R - 1) ** 2)
    check("Q37", "tetrahedron [H6 is REFUTED], all s: H Z != 0; on the kernel <H> = -2(r-1)(r+3)/(r^2+2) != 0; the true zero modes have the weights (r-1)^2/(2(r^2+3)) in the kernel, (r+3)^2/(4(r^2+3)) in the (khat x eps) copy, (r-1)^2/(4(r^2+3)) in the eps copy (exact)", ok)
    QN = {nm: mmul(Qm, Nt) for nm, Qm in (("E", QE), ("T1", QT1), ("T2", QT2))}
    d4 = 4 * den
    ok = (mtr(QN["E"]) * (s + 2) == d4 * (-2) * (R - 1) * (R + 3) and mtr(QN["T1"]) * (s + 2) == d4 * (R - 1) ** 2 and mtr(QN["T2"]) * (s + 2) == d4 * (R + 3) ** 2)
    ok &= (mtrprod(QN["E"], QN["T1"]) * (s + 2) ** 2 == d4 * den * 2 * (R - 1) ** 4
           and mtrprod(QN["E"], QN["T2"]) * (s + 2) ** 2 == d4 * den * 2 * (R - 1) ** 2 * (R + 3) ** 2
           and mtrprod(QN["T1"], QN["T2"]) * (s + 2) ** 2 == d4 * den * (R - 1) ** 2 * (3 * R + 1) ** 2)
    ok &= mtrprod(mmul(QN["E"], QN["T1"]), QN["T2"]) * (s + 2) ** 3 == d4 * den * den * (-2) * (R - 1) ** 4 * (R + 3) * (3 * R + 1)
    check("Q37b", "tetrahedron, all s (by-product): in the three G8 copies (kernel K, khat x eps = B, eps = E) H is the 3x3 matrix (1/(s+2)) [[-2(r-1)(r+3), sqrt2 (r-1)^2, sqrt2 (r-1)(r+3)], [., (r-1)^2, -(r-1)(3r+1)], [., ., (r+3)^2]] up to phases of the basis (diagonal, |off-diagonal|^2 and the triple product verified exactly); null vector (sqrt2 (r-1), r+3, r-1)", ok)
    worst = 0.0
    Zn = to_np(QE)
    # an independent numerical construction of the kernel from the project's frames
    Phi = np.zeros((12, 16), dtype=complex)
    for a, d in enumerate(tet_dirs):
        k_, p_, pol_, sp_ = site_fn(2.0, d)
        for lam in range(2):
            ev = np.array(pol_[lam][1:])
            bv = np.cross(np.array(d), ev)
            for sp in range(2):
                for comp in range(3):
                    Phi[2 * comp + sp, 4 * a + 2 * sp + lam] = ev[comp]
                    Phi[6 + 2 * comp + sp, 4 * a + 2 * sp + lam] = bv[comp]
    Zsvd = np.eye(16) - np.linalg.pinv(Phi) @ Phi
    devZ = abs(Zsvd - Zn).max()
    rankPhi = int(np.linalg.matrix_rank(Phi))
    for sv in (2.0, 3.0, 5.7):
        r = math.sqrt(sv)
        wv, Vv = np.linalg.eigh(restricted(sv, tet_dirs))
        V0 = Vv[:, [i for i in range(16) if abs(wv[i]) < 1e-9]]
        worst = max(worst, abs(V0.shape[1] - 4) + abs(np.trace(V0.conj().T @ Zn @ V0).real / 4 - (r - 1) ** 2 / (2 * (sv + 3))))
    Hk = restricted(2.0, tet_dirs)
    hz = float(np.linalg.norm(Hk @ Zn, 2))
    check("Q38", "tetrahedron [H6], PROJECT's matrix and frames (numerical): the map has rank %d and its kernel projector (pseudo-inverse) equals my exact Z to %.1e; weight of the four zero modes of H in the kernel = (r-1)^2/(2(s+3)) at s = 2, 3, 5.7 (max deviation %.1e), i.e. 0.0172 at s = 2, not 1; operator norm of H Z at s = 2 is %.4f, not 0"
          % (rankPhi, devZ, worst, hz), worst < 1e-10 and hz > 0.5 and rankPhi == 12 and devZ < TOL)
    # helicity share
    P32 = mzero(16)
    for a, st in enumerate(tet):
        sn = sigdot(st["n"])
        for sg in (1, -1):
            ps = mscale(madd(meye(2), mscale(sn, sg)), H_)
            pp = [[C(H_), -I1 * H_ * sg], [I1 * H_ * sg, C(H_)]]
            for i in range(2):
                for j in range(2):
                    for l in range(2):
                        for mm_ in range(2):
                            P32[4 * a + 2 * i + l][4 * a + 2 * j + mm_] = P32[4 * a + 2 * i + l][4 * a + 2 * j + mm_] + ps[i][j] * pp[l][mm_]
    ok = meq(mmul(P32, P32), P32) and mtr(P32) == C(8) and mtrprod(Pi0, P32) * (s + 3) == 4 * norm * (s + 2)
    check("Q39", "tetrahedron (by-product), all s: the share of total helicity +-3/2 in the zero modes is (s+2)/(s+3) exactly (the project found 4/5 and 5/6 numerically at s = 2, 3)", ok)
    ok = (miszero(comm(P32, Pr["G8"])) and mtrprod(P32, Pr["G6"]) == ZERO and mtrprod(P32, Pr["G7"]) == ZERO and mtrprod(P32, Pr["G8"]) == C(8)
          and all(miszero(comm(P32, D)) for D in Dg.values()))
    check("Q39b", "tetrahedron: the projector on total helicity +-3/2 commutes with the group; its 8 states are 2 G8, and the 8 states of total helicity +-1/2 are G6 + G7 + G8 (exact traces 0, 0, 8) - as induction from the stabiliser C3v of a direction predicts", ok)
    # kappa
    N1 = [[x.coeff_ka(1) for x in row] for row in Ntk]               # dH/dkappa at 0 is N1/denk
    sl = mtrprod(Pi0, N1)                                            # = 4 norm denk x slope
    check("Q40", "tetrahedron [K7], all s: d/dkappa of the massless four-fold level at kappa = 0 is Tr(Pi0 dH/dkappa)/4 = -4(s-1)(s+7)/((s+2)(s+3)) (exact; first-order perturbation of an isolated level)",
          sl * (s + 2) * (s + 3) == -4 * (s - 1) * (s + 7) * 4 * norm * denk)
    tk = {a: mtrprod(Pr[a], Ntk) for a in Pr}
    ok = (tk["G6"] * R * (s + 2) == 2 * denk * (R - 1) * (8 * (s + R + 1) + (R + 1) * (s + R + 2) * KA * (4 + (R + 1) * KA))
          and tk["G7"] * R * (s + 2) == 2 * denk * (R + 1) * (8 * (s - R + 1) - (R - 1) * (s - R + 2) * KA * (4 - (R - 1) * KA))
          and tk["G8"] * 3 * (s + 2) == 12 * denk * (16 - 4 * (s - 1) * KA - (s - 1) * (s + 3) * KA * KA))
    check("Q41", "tetrahedron with kappa, all s (by-product): G6 = (r-1)[8(r^2+r+1) + (r+1)(r^2+r+2) ka (4+(r+1)ka)]/(r(r^2+2)), G7 = the same with r -> -r, mean of G8 = [16 - 4(s-1)ka - (s-1)(s+3)ka^2]/(3(s+2)) (exact)", ok)
    ok = all(v.deg_ka() == 2 and v.coeff_ka(1) != 2 * v.coeff_ka(2) for v in tk.values())
    check("Q42", "tetrahedron: the type means are NOT functions of (1+kappa)^2 alone (coefficient of ka differs from twice that of ka^2 for G6, G7 and the G8 mean) - the property H3 is special to the planar symbol", ok)
    worst = 0.0
    for sv in S_GRID:
        r = math.sqrt(sv)
        for kap in K_GRID:
            Hp = restricted(sv, tet_dirs, kappa=kap)
            ex = {"G6": (r - 1) * (8 * (sv + r + 1) + (r + 1) * (sv + r + 2) * kap * (4 + (r + 1) * kap)) / (r * (sv + 2)),
                  "G7": (r + 1) * (8 * (sv - r + 1) - (r - 1) * (sv - r + 2) * kap * (4 - (r - 1) * kap)) / (r * (sv + 2)),
                  "G8": (16 - 4 * (sv - 1) * kap - (sv - 1) * (sv + 3) * kap * kap) / (3 * (sv + 2))}
            for a in Pn:
                worst = max(worst, abs(np.trace(Pn[a] @ Hp) / np.trace(Pn[a]) - ex[a]))
    check("Q43", "tetrahedron: the closed forms of Q41 against Tr(P H)/Tr(P) from the PROJECT's matrix at s in %s, kappa in %s (max deviation %.1e)" % (S_GRID, K_GRID, worst), worst < TOL)
    worst = 0.0
    for sv in (1.5, 2.0, 3.0, 7.0):
        lev = lambda kap: min((abs(v), v) for v, mlt in clusters(np.linalg.eigvalsh(restricted(sv, tet_dirs, kappa=kap))) if mlt == 4)[1]
        worst = max(worst, abs((lev(1e-4) - lev(-1e-4)) / 2e-4 + 4 * (sv - 1) * (sv + 7) / ((sv + 2) * (sv + 3))))
    check("Q44", "tetrahedron [K7], PROJECT's matrix: central difference (h = 1e-4) of the massless level at s = 1.5, 2, 3, 7 against the formula (max deviation %.1e)" % worst, worst < 1e-6)

    # ------------------------------------------------------------------------------------------------ planar symbol
    note("=== 3. By-products outside the label: the planar symbol t(u; s) at general angle (exact at rational tan(u/4), r symbolic)")
    note("Proof by interpolation: with c = cos(u/2), q = sin(u/2), every identity below is 'polynomial in (c, q) of total degree <= d' = 0;")
    note("on c = (1-x^2)/(1+x^2), q = 2x/(1+x^2) it becomes (polynomial of degree <= 2d in x)/(1+x^2)^d, so 2d+1 distinct rational x suffice.")
    note("Degree count at kappa = 0: link entries of Nt have degree <= 3 in (cos u, sin u) [ubar_b: 1, eps_b: 1, D_ab or Q_ab: 1], i.e. <= 6 in (c, q); x phase: 7.")
    note("With kappa: one more power from eps_b-slash k_b-slash, i.e. <= 8, x phase: 9.")
    taus = [Fr(k, 7) for k in range(-20, 21) if k != 0] + [Fr(3, 2), Fr(5, 3)]
    okK2 = okK4a = okK4b = okK4c = okblk = okfw = True
    nwrong = 0
    store0 = []
    tmat = kb._compton_tools()[1]                                            # the project's planar amplitude (floating point)
    devA = 0.0
    for tau in taus:
        c2 = (1 - tau * tau) / (1 + tau * tau)
        s2 = 2 * tau / (1 + tau * tau)
        cu, su = c2 * c2 - s2 * s2, 2 * s2 * c2
        n1 = [C(cu), C(su), ZERO]
        pair = [make_site(XV, cross(ZV, XV), ZV), make_site(n1, cross(ZV, n1), ZV)]
        Np, dp = restricted_exact(pair)
        Dab = (s + 1) + cu * (s - 1)
        ph = C(c2) + I1 * s2
        A = [[ph * Np[5][1], ph * Np[5][2]], [ph.conj() * Np[6][1], ph.conj() * Np[6][2]]]       # A den
        store0.append([A[i][j] * (1 + tau * tau) ** 7 for i in range(2) for j in range(2)])
        if tau in (Fr(3, 7), Fr(-9, 7), Fr(3, 2), Fr(1), Fr(-2, 7)):
            uf = 4 * math.atan(float(tau))
            for sv in (1.7, 3.0, 6.1):
                Tp = tmat(sv, 0.0, uf)[0]
                Ap = np.diag([cmath.exp(1j * uf / 2), cmath.exp(-1j * uf / 2)]) @ Tp[np.ix_((0, 1), (0, 1))]
                rv = math.sqrt(sv)
                Am = np.array([[A[i][j].to_complex(rv) for j in range(2)] for i in range(2)]) / dp.to_complex(rv)
                devA = max(devA, abs(Ap - Am).max())
        Xp = (A[0][0] + A[1][1]) * H_
        Y = R * c2 * ((3 * s - 1) + (s + 1) * cu) + 2 * I1 * (s + 1) * s2 ** 3
        okK2 &= (dp == 2 * R * (s - 1) * 2 * s * Dab) and (Xp * R * Dab == Y * dp)
        Ywrong = R * c2 * ((3 * s + 1) + (s + 1) * cu) + 2 * I1 * (s + 1) * s2 ** 3
        nwrong += (Xp * R * Dab == Ywrong * dp)
        disc = (A[0][0] + A[1][1]) ** 2 - 4 * (A[0][0] * A[1][1] - A[0][1] * A[1][0])
        rhs = 16 * s2 ** 2 * ((s - 1) ** 2 * s2 ** 2 - 4 * s * c2 ** 2) * (R * c2 - I1 * s2) ** 2
        okK4a &= (disc * s * Dab * Dab == rhs * dp * dp)
        for off in (A[0][1], A[1][0]):
            okK4b &= (off * off.conj() * s * Dab == 2 * (s - 1) ** 2 * s2 ** 4 * dp * dp)
        okK4c &= (A[0][1] * A[1][0] * s * Dab * Dab == 4 * (s - 1) ** 2 * s2 ** 4 * (R * c2 - I1 * s2) ** 2 * dp * dp)
        okblk &= not any(Np[4 + i][j] for i in (1, 2) for j in (0, 3)) and not any(Np[4 + i][j] for i in (0, 3) for j in (1, 2))
        okfw &= all(Np[4 * a + i][4 * a + j] == (2 * dp if i == j else ZERO) for a in range(2) for i in range(4) for j in range(4))
    # the hand conversion of the right-hand side of K4 to (c, q), checked in floating point
    worst = 0.0
    for _ in range(20):
        sv, u = rng.uniform(1.1, 9.0), rng.uniform(-3.0, 3.0)
        r = math.sqrt(sv)
        th = 2 * math.atan(math.tan(u / 2) / r)
        wv = 1 + (sv - 1) / 2 * (1 - math.cos(th))
        lhs = (4 / wv) * ((wv - 1) ** 2 - math.sin(th) ** 2) * cmath.exp(-1j * th)
        c_, q_ = math.cos(u / 2), math.sin(u / 2)
        Df = (sv + 1) + (sv - 1) * math.cos(u)
        worst = max(worst, abs(lhs - 16 * q_ ** 2 * ((sv - 1) ** 2 * q_ ** 2 - 4 * sv * c_ ** 2) * (r * c_ - 1j * q_) ** 2 / (sv * Df ** 2)))
        worst = max(worst, abs((wv - 1) ** 2 / wv - 2 * (sv - 1) ** 2 * q_ ** 4 / (sv * Df)))
        worst = max(worst, abs(cmath.exp(-1j * th) - 2 * (r * c_ - 1j * q_) ** 2 / Df))
    okdeg = all(lagrange_eval(taus[:15], [st_[e] for st_ in store0[:15]], taus[m_]) == store0[m_][e] for m_ in range(15, len(taus)) for e in range(4))
    check("S00", "degree bound confirmed at kappa = 0: for each entry of A(u) den, (entry)(1+x^2)^7 at the other %d points coincides exactly with the degree-14 interpolant through the first 15 points (x = tan(u/4))"
          % (len(taus) - 15), okdeg)
    check("S00b", "my link operator A(u) = diag(e^{iu/2}, e^{-iu/2}) T_block(0 -> u) equals the PROJECT's (its tmat and its basis 'spin up, normal' + 'spin down, in-plane') at 5 angles x 3 energies (max deviation %.1e)" % devA, devA < TOL)
    check("S01", "planar pair, reflection in the plane: the link block {up & normal, down & in-plane} decouples from the other block at all %d rational angles (exact)" % len(taus), okblk)
    check("S01b", "[K0] the forward 4x4 block is 2 x identity for all s at kappa = 0 also for the %d other directions of these pairs (exact)" % len(taus), okfw)
    xx = KA                                                                  # a formal variable standing for cos u
    check("S02b", "[K2, consequence] Re t - 2 cos(u/2) = cos(u/2) (s - 3)(1 - cos u)/[(s+1)+(s-1)cos u] (polynomial identity in s and cos u): zero for all u iff s = 3",
          ((3 * s - 1) + (s + 1) * xx) - 2 * ((s + 1) + (s - 1) * xx) == (s - 3) * (1 - xx))
    check("S02", "[K2] t(u; s) = {cos(u/2)[(3s-1)+(s+1)cos u] + 2i(s+1)sin^3(u/2)/sqrt s}/[(s+1)+(s-1)cos u]: exact for all s at %d rational tan(u/4); degree <= 9 in (c, q) needs 19 points => holds for all u" % len(taus), okK2)
    try:
        import sympy as sp
        rr_, Tt = sp.symbols("r T", positive=True)                               # T = tan(u/2)
        ct, st_ = (rr_ ** 2 - Tt ** 2) / (rr_ ** 2 + Tt ** 2), 2 * rr_ * Tt / (rr_ ** 2 + Tt ** 2)   # theta = 2 arctan(T/r)
        ww = 1 + (rr_ ** 2 - 1) / 2 * (1 - ct)
        c2s, q2s = 1 / (1 + Tt ** 2), Tt ** 2 / (1 + Tt ** 2)                    # cos^2(u/2), sin^2(u/2)
        Ds_ = (rr_ ** 2 + 1) + (rr_ ** 2 - 1) * (c2s - q2s)
        rc_iq_sq = (rr_ - sp.I * Tt) ** 2 * c2s                                  # (r c - i q)^2
        conv = [sp.cancel((4 / ww) * ((ww - 1) ** 2 - st_ ** 2) * (ct - sp.I * st_) - 16 * q2s * ((rr_ ** 2 - 1) ** 2 * q2s - 4 * rr_ ** 2 * c2s) * rc_iq_sq / (rr_ ** 2 * Ds_ ** 2)),
                sp.cancel((ww - 1) ** 2 / ww - 2 * (rr_ ** 2 - 1) ** 2 * q2s ** 2 / (rr_ ** 2 * Ds_)),
                sp.cancel((ct - sp.I * st_) - 2 * rc_iq_sq / Ds_)]
        how = "sympy cancel gives 0, and numerically"
    except ImportError:
        conv = [0, 0, 0]
        how = "sympy not available, numerically only:"
    check("S02c", "negative control: the same test rejects a deliberately wrong formula (3s+1 in place of 3s-1) at all but %d of the %d points" % (nwrong, len(taus)), nwrong <= 2)
    check("S03", "[K4] (Tr A)^2 - 4 det A = (4/w)((w-1)^2 - sin^2 theta) e^{-i theta}: exact for all s at %d rational tan(u/4); degree <= 18 needs 37 points => holds for all u (rewriting of the right side in cos(u/2), sin(u/2): %s max deviation %.1e)"
          % (len(taus), how, worst), okK4a and worst < 1e-9 and len(taus) >= 37 and all(c_ == 0 for c_ in conv))
    check("S04", "[K4] |A12|^2 = |A21|^2 = (w-1)^2/w and A12 A21 = ((w-1)^2/w) e^{-i theta}: exact for all s at %d rational tan(u/4); degree <= 18 needs 37 points => holds for all u" % len(taus), okK4b and okK4c)
    okH3 = okt0 = True
    storek = []
    for tau in taus:
        c2 = (1 - tau * tau) / (1 + tau * tau)
        s2 = 2 * tau / (1 + tau * tau)
        cu, su = c2 * c2 - s2 * s2, 2 * s2 * c2
        n1 = [C(cu), C(su), ZERO]
        pair = [make_site(XV, cross(ZV, XV), ZV), make_site(n1, cross(ZV, n1), ZV)]
        Npk, dpk = restricted_exact(pair, with_ka=True)
        ph = C(c2) + I1 * s2
        Xp = (ph * Npk[5][1] + ph.conj() * Npk[6][2]) * H_
        storek.append(Xp * (1 + tau * tau) ** 9)
        okH3 &= (Xp.deg_ka() <= 2) and (Xp.coeff_ka(1) == 2 * Xp.coeff_ka(2))
        okt0 &= ((Npk[1][1] + Npk[2][2]) * H_ == 2 * dpk)
    okdegk = all(lagrange_eval(taus[:19], storek[:19], taus[m_]) == storek[m_] for m_ in range(19, len(taus)))
    check("S05a", "degree bound confirmed with kappa: (t den)(1+x^2)^9 at the other %d points coincides exactly with the degree-18 interpolant through the first 19 points" % (len(taus) - 19), okdegk)
    check("S05", "[H3] the symbol with the Pauli term is t(u; s, kappa) = a(u, s) + b(u, s)(1+kappa)^2: exact for all s at %d rational tan(u/4); degree <= 9 needs 19 points => holds for all u; and t(0; s, kappa) = 2" % len(taus), okH3 and okt0)
    # ---- K8: the vertices are the standard Pauli vertex, and the magnetic coupling is multiplied by (1 + kappa)
    ok = True
    for mu in range(4):
        for nu in range(4):
            cm = msub(mmul(gam4[mu], gam4[nu]), mmul(gam4[nu], gam4[mu]))        # [g^mu, g^nu] = -2i sigma^{mu nu}
            ok &= meq(mscale(cm, Fr(-1, 2)), msub(mscale(ID4, metric[mu] if mu == nu else 0), mmul(gam4[mu], gam4[nu])))
    okd = True
    for st in tri + tet:
        pm = madd(madd(mscale(G0, s + 1), mscale(gamdot(st["n"]), s - 1)), mscale(ID4, -2 * R))      # 2r (pslash - 1), p = (E, -kap n)
        for sp in range(2):
            Wv = spinor_W(st, sp)
            okd &= all(not x for x in mvec(pm, Wv))
            for sp2 in range(2):
                okd &= vdot(bar(spinor_W(st, sp2)), Wv) == (4 * R if sp == sp2 else ZERO)                # ubar u = 2
    okm = True
    Ez = mscale(gamdot(ZV), -1)                                                  # eps = (0, z), orthogonal to q = p_b - p_a in the plane
    for a in range(3):
        for b in range(3):
            if a != b:
                dn = [x - y for x, y in zip(tri[b]["n"], tri[a]["n"])]
                Vq = madd(mscale(mmul(Ez, gamdot(dn)), s - 1), mscale(Ez, 4 * R))                        # 2r eps-slash (q-slash + 2)
                for sp in range(2):
                    for sp2 in range(2):
                        okm &= not vdot(bar(spinor_W(tri[b], sp2)), mvec(Vq, spinor_W(tri[a], sp)))
    check("S06", "[K8] (a) i sigma^{mu nu} = -g^mu g^nu + g^{mu nu}, so eps-slash -+ (ka/2) eps-slash k-slash = eps_mu [g^mu + (i ka/2) sigma^{mu nu} q_nu] with q = +k1 (absorbed), -k2 (emitted): the standard Pauli vertex with F2 = kappa; (b) spinors obey (pslash - 1) u = 0, ubar u = 2; (c) for eps.p = eps.q = 0: ubar(p')[eps-slash - (ka/2) eps-slash q-slash]u(p) = (1 + ka) ubar(p') eps-slash u(p) (exact, electron pairs of the triangle)",
          ok and okd and okm)

    # ------------------------------------------------------------------------------------------------ dump
    if dump:
        path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "generators_exact.txt")
        with open(path, "w") as fh:
            fh.write("Exact matrices of the generators on the states |site a, spin, polarisation>, index = 4 a + 2 spin + pol\n")
            fh.write("(spin 0 = up along z, 1 = down; pol 0 = e1 = unit(z x n), 1 = e2 = n x e1).  Entry format: row col value.\n")
            fh.write("D(g, U)|a, s, l> = sum_{s', l'} U_{s' s} (e_{l'}(g n_a) . g e_l(n_a)) |g(a), s', l'>;  electron parity eta = +1.\n\n")
            for nm, sites_, gens_ in (("triangle (D3h)", tri, D3h_gens()), ("tetrahedron (Td)", tet, Td_gens())):
                for gn, (g, U) in gens_.items():
                    D = rep_matrix(g, U, sites_)
                    fh.write("%s, generator %s:\n  g = %s\n  U = %s\n" % (nm, gn, [[fmt(x) for x in row] for row in g], [[fmt(x) for x in row] for row in U]))
                    for i in range(len(D)):
                        for j in range(len(D)):
                            if D[i][j]:
                                fh.write("  %2d %2d  %s\n" % (i, j, fmt(D[i][j])))
                    fh.write("\n")
        note("generator matrices written to " + path)

    tags = [t for t, ok in RESULTS]
    assert len(tags) == len(set(tags)), "duplicate check tags"
    nfail = sum(1 for t, ok in RESULTS if not ok)
    note("elapsed %.1f s" % (time.time() - T_START))
    print("[SUM] %d checks, %d failed ... %s" % (len(RESULTS), nfail, "OK" if nfail == 0 else "FAIL"))
    return 0 if nfail == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
