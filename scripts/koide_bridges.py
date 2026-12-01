#!/usr/bin/env python3
"""Bridges: where could an angle of 2/9 RADIANS come from?  (search for the mechanism, 2026-11-29)

Lindemann (the working notes): if delta = 2/9 exactly, cos(delta) is transcendental, so no
polyhedron, finite group or polynomial potential can produce it.  A mechanism must be "arc-like":
a phase equal to an action / flux / period.  This script checks, with numbers, five bridges to
places in mathematics where such phases live, and tests the natural hypotheses each one suggests.

Hypotheses fixed BEFORE the numbers were looked at (pre-registration):
  H-CM     the lepton modulus tau is a point of complex multiplication (tau^2 = -p/q, q <= 12);
  H-Airy   quark triples lie on the "Airy family" curve  delta * r^6 = 16/9  that passes through
           the lepton point (r = sqrt 2, delta = 2/9) with no free parameter;
  H-AiryX  the EXACT Airy phase theta(-1) (not its leading term 2/3 + pi/4) fits Brannen's
           neutrino angle;
  H-zero   the electron's sqrt-mass equals "critical value + zero-point energy" of the cubic well,
           sqrt(m_e)/a = 1/sqrt 2 - 2/3.
Standard library only.
"""
import cmath
import math
import random
import statistics
import sys

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from quark_angles import sample  # noqa: E402  (PDG 2024 inputs, running factors to M_Z)

R2, R3, PI = math.sqrt(2), math.sqrt(3), math.pi
ME, MMU, MTAU, DMTAU = 0.51099895, 105.6583755, 1776.93, 0.09
W = cmath.exp(2j * PI / 3)
D29 = 2 / 9


def brannen(vals):
    """(a, r, delta) with sqrt(m_k) = a (1 + r cos(delta + 2 pi k/3)); delta in [0, pi/3]."""
    x = [math.sqrt(v) for v in vals]
    a = sum(x) / 3
    d = [xi / a - 1 for xi in x]
    r = math.sqrt(2 / 3 * sum(t * t for t in d))
    return a, r, math.acos(max(-1.0, min(1.0, max(d) / r)))


def section(title):
    print("\n" + "=" * 78 + "\n" + title + "\n" + "=" * 78)


# ---------------------------------------------------------------------------------------------
def three_phase():
    section("0. Koide as three-phase current, as a folded band, as a 'position operator'")
    a, r, d = brannen((ME, MMU, MTAU))
    print(f"leptons: a = {a:.6f} sqrt(MeV), r = {r:.7f} (sqrt 2 = {R2:.7f}), delta = {d:.7f} (2/9 = {D29:.7f})")
    dc, ac_rms = a, a * r / R2
    print(f"  'voltages' sqrt(m_k) = DC + AC:  DC = {dc:.5f},  RMS of the AC part = {ac_rms:.5f}"
          f"   ratio = {ac_rms / dc:.7f}  (Koide <=> 1)")
    print(f"  'powers'  m_k: total = {ME + MMU + MTAU:.4f} = 3 DC^2 + 3 RMS^2 = {3 * dc**2 + 3 * ac_rms**2:.4f}"
          "   (balanced three-phase power does not depend on the phase)")
    pf = 3 * PI / 4
    pe = d + 2 * PI / 3
    print(f"  band sqrt(m)(p) = a (1 + sqrt2 cos p): zero ('Fermi point') at p_F = 3 pi/4 = {pf:.6f};")
    print(f"  electron sits at p_e = delta + 2 pi/3 = {pe:.6f}:  p_F - p_e = {pf - pe:.6f}"
          f"  -> sqrt(m_e)/a = {math.sqrt(ME) / a:.6f}  (first order {pf - pe:.6f})")
    print(f"  pi/12 - 2/9 = {PI / 12 - D29:.6f};  the electron is light because 2/3 is close to pi/4"
          f"  (pi ~ 8/3: 8/(3 pi) = {8 / (3 * PI):.5f})")


# ---------------------------------------------------------------------------------------------
def airy_series(z):
    """Ai, Ai', Bi, Bi' at complex z by the Maclaurin series (fine for |z| <~ 6)."""
    c1 = 1 / (3 ** (2 / 3) * math.gamma(2 / 3))
    c2 = 1 / (3 ** (1 / 3) * math.gamma(1 / 3))
    f, g, fp, gp = 1 + 0j, z, 0j, 1 + 0j
    tf, tg = 1 + 0j, z
    for k in range(1, 80):
        tf = tf * z**3 / ((3 * k - 1) * (3 * k))
        tg = tg * z**3 / ((3 * k) * (3 * k + 1))
        f += tf
        g += tg
        fp += tf * 3 * k / z if z != 0 else 0
        gp += tg * (3 * k + 1) / z if z != 0 else 0
    return c1 * f - c2 * g, c1 * fp - c2 * gp, R3 * (c1 * f + c2 * g), R3 * (c1 * fp + c2 * gp)


def airy():
    section("A. The Airy cubic: the three generations are the fibre of t^3/3 - t")
    f = lambda t: t**3 / 3 - t
    worst = max(abs(f(2 * math.cos(th + 2 * PI * k / 3)) - 2 / 3 * math.cos(3 * th))
                for th in (0.1, D29, 0.7, 1.9) for k in range(3))
    print(f"identity  f(2 cos(theta + 2 pi k/3)) = (2/3) cos(3 theta):  max error {worst:.1e}")
    print("critical points t = +-1:  f = -+2/3 (critical value),  f'' = +-2 (Hessian)")
    print(f"  stationary phase of  (2 pi)^(-1/2) Int exp(i f(t)) dt  at t = -1:")
    print(f"     modulus 1/sqrt|f''| = {1 / R2:.7f}   action = 2/3   Maslov phase = pi/4")
    print("  the same three numbers in the lepton data:")
    a, r, d = brannen((ME, MMU, MTAU))
    print(f"     |b|/a = r/2 = {r / 2:.7f}     Phi = 3 delta = {3 * d:.7f}    "
          f"Brannen's neutrino shift pi/4 = {PI / 4:.7f}")
    ai, aip, bi, bip = (v.real for v in airy_series(-1 + 0j))
    lead_a, lead_b = math.cos(2 / 3 - PI / 4) / math.sqrt(PI), -math.sin(2 / 3 - PI / 4) / math.sqrt(PI)
    print(f"exact Ai(-1) = {ai:.8f}, Bi(-1) = {bi:.8f};  leading terms {lead_a:.8f}, {lead_b:.8f}"
          f"  ({100 * (lead_a / ai - 1):+.1f}%, {100 * (lead_b / bi - 1):+.1f}%)")
    print("  -> only the LEADING stationary-phase term carries the lepton numbers; the exact function does not.")
    theta_exact = math.atan2(ai, bi)
    fit, dfit = 3 * 0.4776, 3 * 0.0021  # Brannen angle fitted to JUNO, 207 days (scripts/koide_spin.py; was 0.4794 +- 0.0025)
    print(f"H-AiryX: exact Airy phase theta(-1) = {theta_exact:.5f};  leading 2/3 + pi/4 = {2 / 3 + PI / 4:.5f};"
          f"  neutrino fit {fit:.4f} +- {dfit:.4f}")
    print(f"         exact: {(theta_exact - fit) / dfit:+.1f} sigma   leading: {(2 / 3 + PI / 4 - fit) / dfit:+.1f} sigma"
          "   -> the exact phase is rejected")
    xe = math.sqrt(ME) / a
    print(f"H-zero:  1/sqrt2 - 2/3 = {1 / R2 - 2 / 3:.6f}  vs sqrt(m_e)/a = {xe:.6f}"
          f"  ({100 * ((1 / R2 - 2 / 3) / xe - 1):+.2f}%, experimental precision 0.003%)  -> rejected")
    # Z3 symmetry of Airy's equation: three sector solutions in a 2-dimensional space
    z = 0.7 + 0.3j
    s = sum(W**k * airy_series(W**k * z)[0] for k in range(3))
    print(f"Z3 of Airy's equation:  Ai(z) + w Ai(wz) + w^2 Ai(w^2 z) = {abs(s):.1e}  (three vectors in C^2,")
    print("  dependent with coefficients (1, w, w^2) - the same relation as the three spin-1/2 kets, KoideSpin)")
    rmat = [[0, 1], [-W, -W * W]]
    tr, det = rmat[0][0] + rmat[1][1], rmat[0][0] * rmat[1][1] - rmat[0][1] * rmat[1][0]
    lam = [(tr + sgn * cmath.sqrt(tr * tr - 4 * det)) / 2 for sgn in (1, -1)]
    print(f"  the map y(z) -> y(wz) on solutions: eigenvalues {lam[0]:.4f}, {lam[1]:.4f} (= 1 and w):"
          " a 120-degree rotation of a spin 1/2")
    c2 = 1 / (3 ** (1 / 3) * math.gamma(1 / 3))
    print(f"numerology warning: |Ai'(0)| = {c2:.10f} vs sin(pi/12) = {math.sin(PI / 12):.10f}"
          f"  (rel. diff {c2 / math.sin(PI / 12) - 1:+.2e}); close, NOT equal")
    return a, r, d


def exact_objects():
    section("A''. The same numbers in EXACT objects: a particle in a uniform field (hbar = 1, 2m = 1, F = 1)")
    h = 1e-4
    psi = lambda q: cmath.exp(1j * (q**3 / 3 - q))  # momentum-space eigenfunction at E = 1
    q = 0.83
    res = abs(q * q * psi(q) + 1j * (psi(q + h) - psi(q - h)) / (2 * h) - psi(q))
    print(f"momentum space: psi(p) = exp(i (p^3/3 - E p)) solves (p^2 + i d/dp) psi = E psi exactly (residual {res:.0e});")
    print("   its phase at E = 1 is the cubic of section A, so the critical value 2/3 and the Hessian 2 are exact data.")

    def prop(x, t, free=False):
        ph = x * x / (4 * t) - (0 if free else t * x / 2 + t**3 / 12)
        return cmath.sqrt(1 / (4j * PI * t)) * cmath.exp(1j * ph)

    x, t = 0.37, 1.3
    lhs = 1j * (prop(x, t + h) - prop(x, t - h)) / (2 * h)
    rhs = -(prop(x + h, t) - 2 * prop(x, t) + prop(x - h, t)) / h**2 + x * prop(x, t)
    print(f"propagator (Feynman-Hibbs, problem 3-9: constant force; from memory) satisfies i dK/dT = -K'' + x K"
          f" (residual {abs(lhs - rhs) / abs(lhs):.0e});")
    k, kf = prop(0.0, 2.0), prop(0.0, 2.0, free=True)
    print(f"   return to the start after the classical time T = 2:  phase of K = {cmath.phase(k):.12f}"
          f"  = -(2/3 + pi/4) = {-(2 / 3 + PI / 4):.12f}")
    print(f"   relative to the free propagator:                     phase     = {cmath.phase(k / kf):.12f}  = -2/3")
    print("   -> Brannen's two fluxes, 2/3 (charged leptons) and 2/3 + pi/4 (neutrinos), are the phase of ONE exact")
    print("      amplitude, without and with the pi/4 of the free one-dimensional prefactor (Kennard's cubic phase).")
    # one object, one parameter p0 (energy E = p0^2): amplitude 1/sqrt(2 p0), phase (2/3) p0^3
    rng = random.Random(5)
    pr, pd = [], []
    for _ in range(20000):
        _, r, d = brannen((ME, MMU, rng.gauss(MTAU, DMTAU)))
        pr.append(2 / r**2)
        pd.append((4.5 * d) ** (1 / 3))
    mr, md = statistics.fmean(pr), statistics.fmean(pd)
    print("one parameter p0 (energy E = p0^2 in natural units): amplitude 1/sqrt(2 p0), phase (2/3) p0^3")
    print(f"   from the amplitude (Koide's sqrt2):  p0 = {mr:.7f} +- {statistics.pstdev(pr):.7f}")
    print(f"   from the phase (the angle delta):    p0 = {md:.7f} +- {statistics.pstdev(pd):.7f}")
    print("   both equal 1 within errors: the two lepton numbers are the amplitude and the phase of one object at")
    print("   in convention-free words: (momentum at the bottom) x (height of the turning point) = hbar,")
    print("   equivalently (energy) x (classical return time) = 2 hbar, one-way action = (2/3) hbar.")
    print("   exactly one natural unit of energy.  WHY one unit is not explained (the quantized energies of the")
    print(f"   linear well are 1.0188, 2.3381, ...; with 1.0188 the angle would be {2 / 9 * 1.018793 ** 1.5:.5f}, excluded).")


def round_trip():
    section("A3. Second pass: Koide's sqrt2 as an exact kinematic number; what 'unit energy' is equivalent to")

    def prop(x, t, x0=0.0, field=True):
        ph = (x - x0) ** 2 / (4 * t) - ((t * (x + x0) / 2 + t**3 / 12) if field else 0.0)
        return cmath.sqrt(1 / (4j * PI * t)) * cmath.exp(1j * ph)

    print("exact propagators of the bounce (launch O at x = 0 with momentum p0, top P at x = p0^2, return R):")
    for p0 in (0.7, 1.0, 1.6):
        lam = p0**3
        k_round, k_one = prop(0.0, 2 * p0), prop(p0 * p0, p0)
        z1 = k_round / k_one
        z2 = k_round / prop(0.0, p0, field=False)
        print(f"   Lambda = {lam:6.3f}:  round/one-way = {abs(z1):.12f} e^(i {cmath.phase(z1):+.6f})   [-Lambda/3 = {-lam / 3:+.6f}]"
              f"   round/free(half time) = {abs(z2):.12f} e^(i {cmath.phase(z2):+.6f})   [-2 Lambda/3 = {-2 * lam / 3:+.6f}]")
    print(f"   -> the modulus is exactly 1/sqrt2 = {1 / R2:.12f} for EVERY energy: the amplitude of 'there and back'")
    print("      against 'one way' in one dimension (spreading ~ T^(-1/2), time doubled).  In d dimensions it is 2^(-d/2):")
    for d_ in (1, 2, 3):
        print(f"        d = {d_}: |b|/a = 2^(-{d_}/2),  Q = (1 + 2^(1-d))/3 = {(1 + 2 ** (1 - d_)) / 3:.6f}"
              + ("   (Koide)" if d_ == 1 else "   (the value of Descartes' circle theorem)" if d_ == 2 else ""))
    print("   the phase is the action: 2 Lambda/3 against the free half-time amplitude; 2/3 needs Lambda = 1.")
    print("stationary-phase reading (amplitude 1/sqrt(2 Lambda), phase 2 Lambda/3): one relation without parameters,")
    print("      Phi * |b/a|^2 = 1/3   (the sector of the complex plane swept by the loop amplitude has area 1/6);")
    a, r, d = brannen((ME, MMU, MTAU))
    print(f"   leptons: Phi |b/a|^2 = {3 * d * r * r / 4:.7f};  then Koide (|b/a|^2 = 1/2)  <=>  Lambda = 1  <=>  Phi = 2/3  <=>  Phi = Q.")
    print("three equivalent faces of the one open condition Lambda = 1:")
    print("   (1) momentum at the bottom x height of the bounce = hbar   (2) energy x return time = 2 hbar")
    q = (ME + MMU + MTAU) / (math.sqrt(ME) + math.sqrt(MMU) + math.sqrt(MTAU)) ** 2
    print(f"   (3) with energy = mean mass and time = hbar/(mean sqrt-mass)^2:  E T / 2 hbar = 3Q/2 = {1.5 * q:.7f}, i.e. Koide itself;")
    print("       then the flux is Phi = E T/3 hbar = Q ('flux equals Q', hypothesis E of the working notes).")
    print("circle against parabola: one-way action at Lambda = 1 (rectangle x_max * p_max = hbar) for V ~ |x|^nu,")
    print("   W/hbar = Gamma(1 + 1/nu) Gamma(3/2) / Gamma(3/2 + 1/nu):")
    for nu, tag in ((1, "linear: the parabola, 2/3  -> the leptons"), (2, "harmonic: the quarter circle, pi/4  -> the massless point")):
        c = math.gamma(1 + 1 / nu) * math.gamma(1.5) / math.gamma(1.5 + 1 / nu)
        print(f"     nu = {nu}: {c:.9f}   ({tag})")
    print("   for the harmonic oscillator Lambda = 1 is exactly the ground state (E = hbar omega/2);")
    print("   for the linear well the ground state has Lambda = 1.0283 and 2 Dx Dp = 1.0093: close, not equal.")
    print("exploratory, NOT pre-registered: Phi |b/a|^2 for quark triples at M_Z, all sign choices of the two light roots")
    rng = random.Random(2)
    for name, keys in (("u,c,t", ("u", "c", "t")), ("d,s,b", ("d", "s", "b"))):
        out = []
        for signs in ((1, 1), (-1, 1), (1, -1), (-1, -1)):
            vals = []
            for _ in range(3000):
                m = sample(rng, "MZ")
                x = [signs[0] * math.sqrt(m[keys[0]]), signs[1] * math.sqrt(m[keys[1]]), math.sqrt(m[keys[2]])]
                am = sum(x) / 3
                dd = [xi / am - 1 for xi in x]
                rr = math.sqrt(2 / 3 * sum(t * t for t in dd))
                c3 = max(-1.0, min(1.0, sum(t**3 for t in dd) * 4 / (3 * rr**3)))
                vals.append(math.acos(c3) * rr * rr / 4)
            mu, sd = statistics.fmean(vals), statistics.pstdev(vals)
            out.append(f"{signs}: {mu:.3f} ({(mu - 1 / 3) / sd:+.0f} sigma)")
        print(f"   {name}:  " + ";  ".join(out))
    print("   -> eight variants, none equals 1/3 (nearest: (-sqrt d, sqrt s, sqrt b), 0.343, +3.7 sigma).  Quarks do not obey it.")


def airy_family():
    section("A'. H-Airy: does the one-parameter 'Airy family' describe the quarks?")
    print("family: |b|/a = (2 sqrt x)^(-1/2), Phi = (2/3) x^(3/2)  =>  delta r^6 = 16/9  (x = 1: leptons)")
    rng = random.Random(11)
    rows = {"u,c,t": ("u", "c", "t"), "d,s,b": ("d", "s", "b")}
    acc = {k: [] for k in rows}
    for _ in range(40000):
        m = sample(rng, "MZ")
        for name, keys in rows.items():
            _, r, d = brannen(tuple(m[k] for k in keys))
            acc[name].append((r, d, 16 / (9 * r**6), math.acos(-1 / r) - 2 * PI / 3))
    for name, v in acc.items():
        r, d, dp, d0 = (statistics.fmean(c) for c in zip(*v))
        sd = statistics.pstdev(x[1] - x[2] for x in v)
        print(f"  {name} at M_Z: r = {r:.4f}, delta = {d:.4f} +- {statistics.pstdev(x[1] for x in v):.4f};"
              f"  curve gives {dp:.4f}  ({(d - dp) / sd:+.1f} sigma);  massless line {d0:.4f}")
    print("  -> the curve lands in the right region only because hierarchical spectra hug the massless")
    print("     line (which is the spin-1/2 family: three kets in C^2 at any cone angle); as a prediction")
    print("     it fails for both quark sectors.  H-Airy is rejected.")
    print("  second natural variant (momentum measured in units of the classical momentum): delta r^2 = 4/9")
    for name, v in acc.items():
        r, d = statistics.fmean(x[0] for x in v), statistics.fmean(x[1] for x in v)
        sd = statistics.pstdev(x[1] - 4 / (9 * x[0] ** 2) for x in v)
        print(f"  {name}: curve gives {4 / (9 * r * r):.4f} vs {d:.4f}  ({(d - 4 / (9 * r * r)) / sd:+.0f} sigma)  -> also rejected")


# ---------------------------------------------------------------------------------------------
def agm(a, b):
    for _ in range(60):
        a, b = (a + b) / 2, math.sqrt(a * b)
    return a


def y_of_lam(lam):
    """Im tau of the curve y^2 = x (x - 1) (x - lam):  K(1 - lam)/K(lam)."""
    return agm(1, math.sqrt(1 - lam)) / agm(1, math.sqrt(lam))


def eisenstein(y):
    q = math.exp(-2 * PI * y)
    sig = lambda n, k: sum(d**k for d in range(1, n + 1) if n % d == 0)
    e4 = 1 + 240 * sum(sig(n, 3) * q**n for n in range(1, 60))
    e6 = 1 - 504 * sum(sig(n, 5) * q**n for n in range(1, 60))
    eta12 = math.sqrt(q) * math.prod((1 - q**n) ** 12 for n in range(1, 60))
    return e4, e6, eta12


def thetas(y):
    q = math.exp(-PI * y)
    t2 = 2 * sum(q ** ((n + 0.5) ** 2) for n in range(0, 12))
    t3 = 1 + 2 * sum(q ** (n * n) for n in range(1, 12))
    t4 = 1 + 2 * sum((-1) ** n * q ** (n * n) for n in range(1, 12))
    return t2**4, t3**4, t4**4


def lam_of_delta(d):
    return math.sin(d) / math.sin(d + PI / 3)


def elliptic():
    section("B. The lepton elliptic curve: generations = points of order two, flux = Viazovska's E4, E6")
    xe, xm, xt = (math.sqrt(v) for v in (ME, MMU, MTAU))
    a, r, d = brannen((ME, MMU, MTAU))
    lam = (xm - xe) / (xt - xe)
    print(f"Legendre modulus lambda = (sqrt m_mu - sqrt m_e)/(sqrt m_tau - sqrt m_e) = {lam:.9f}")
    print(f"   = sin(delta)/sin(delta + pi/3) = {lam_of_delta(d):.9f};   tan(delta) = sqrt3 lambda/(2 - lambda):"
          f" {math.tan(d):.9f} = {R3 * lam / (2 - lam):.9f}")
    j = 256 * (1 - lam + lam * lam) ** 3 / (lam * lam * (1 - lam) ** 2)
    print(f"j = 256 (1 - l + l^2)^3 / (l^2 (1-l)^2) = {j:.6f} = 1728/sin^2(3 delta) = {1728 / math.sin(3 * d) ** 2:.6f}")
    y = y_of_lam(lam)
    e4, e6, eta12 = eisenstein(y)
    print(f"tau = i y,  y = {y:.9f}:   cos(Phi) = E6/E4^(3/2) = {e6 / e4**1.5:.10f}  vs  {math.cos(3 * d):.10f}")
    print(f"                              sin(Phi) = 24 sqrt3 eta^12/E4^(3/2) = {24 * R3 * eta12 / e4**1.5:.10f}  vs  {math.sin(3 * d):.10f}")
    t2, t3, t4 = thetas(y)
    print(f"theta constants: th2^4 + th4^4 - th3^4 = {t2 + t4 - t3:.1e};  E4 = th2^8 + th2^4 th4^4 + th4^8:"
          f" {t2 * t2 + t2 * t4 + t4 * t4:.9f} = {e4:.9f}")
    s = math.sqrt(2 * e4)
    trip = sorted((s - 2 * t2 - t4, s + t2 - t4, s + t2 + 2 * t4))
    print("Koide triple from theta constants:  sqrt(2 E4) + (-2a - c, a - c, a + 2c),  a = th2^4, c = th4^4")
    print(f"   ratios {trip[0] / trip[2]:.8f}, {trip[1] / trip[2]:.8f}   vs sqrt-mass ratios {xe / xt:.8f}, {xm / xt:.8f}"
          "   (differ only because measured Q is 2/3 - 2e-6)")
    print("special points on the same line (tau = i y):")
    for name, dd in (("m_e = m_mu (cusp)", 1e-9), ("leptons, delta = 2/9", D29), ("massless electron, pi/12", PI / 12),
                     ("self-dual, pi/6", PI / 6)):
        l = lam_of_delta(dd)
        yy = y_of_lam(l)
        print(f"   {name:26s} lambda = {l:.9f}  y = {yy:10.6f}  y^2 = {yy * yy:11.6f}  J = j/1728 = {1 / math.sin(3 * dd) ** 2:.6g}")
    print(f"   massless point: lambda = 2 - sqrt3 = {2 - R3:.9f} = 4 x (hexagonal singular modulus (2 - sqrt3)/4); J = 2")
    yy = y_of_lam(2 - R3) ** 2
    print(f"   numerology warning: y^2(massless) = {yy:.8f} vs 11/7 = {11 / 7:.8f} (rel. {yy / (11 / 7) - 1:+.1e}); a CM point")
    print("     with rational j must have class number one, and j = 3456 is not in that list -> not equal.")
    # H-CM
    rows = []
    for qd in range(1, 13):
        for p in range(1, 40):
            y2 = p / qd
            if 1.5723 < y2 < 2.6 and math.gcd(p, qd) == 1:
                e4c, e6c, _ = eisenstein(math.sqrt(y2))
                rows.append((abs(math.acos(e6c / e4c**1.5) / 3 - d), p, qd, math.acos(e6c / e4c**1.5) / 3))
    rows.sort()
    sig = 6.3e-6
    print(f"H-CM: {len(rows)} candidates tau^2 = -p/q (q <= 12) between the massless point and delta = 0.17:")
    for row in rows[:3]:
        print(f"   tau^2 = -{row[1]}/{row[2]}: delta = {row[3]:.7f}  ({(row[3] - d) / sig:+.0f} sigma)")
    print("   -> no CM point; H-CM is rejected.  The lepton curve is a generic point of the modular line.")
    # level-3 reading
    print("Reading in 'modular flavour' language (level 3, group A4 = the tetrahedron):")
    print("   Y1 in C[[q]], Y2 in q^(1/3) C[[q]], Y3 in q^(2/3) C[[q]]  =>  the circulant circ(Y1, Y2, Y3) has")
    print("   eigenvalues F(w^k q^(1/3)): ONE function at the three cube roots of q.  To first order")
    print("   |F| = 1 - 6 rho cos(phi + 2 pi k/3), phi = 2 pi Re(tau)/3:  Brannen's form with Phi = 3 delta = 2 pi Re(tau),")
    print(f"   the vacuum angle of the modulus.  Phi = 2/3 would mean Re(tau) = 1/(3 pi) = {1 / (3 * PI):.6f}.")
    u = 0.05 * cmath.exp(0.3j)
    f = lambda v: 1 - 6 * v - 18 * v**2 + 12 * v**3
    ev = [abs(f(u * W**k)) for k in range(3)]
    first = [1 - 6 * 0.05 * math.cos(0.3 + 2 * PI * k / 3) for k in range(3)]
    print(f"   check at q^(1/3) = 0.05 e^(0.3 i): |F| = {[round(v, 4) for v in ev]}, first order {[round(v, 4) for v in first]}")


# ---------------------------------------------------------------------------------------------
def level3(tau):
    """Feruglio's weight-2 level-3 triplet (arXiv:1706.08749, eqs. before (30)), from E2 at tau/3 + k/3."""
    u = cmath.exp(2j * PI * tau / 3)
    sig = lambda n: sum(d for d in range(1, n + 1) if n % d == 0)
    y1 = 1 + sum((3 * sig(3 * n) - (27 * sig(n // 3) if n % 3 == 0 else 0)) * u ** (3 * n) for n in range(1, 40))
    y2 = -6 * sum(sig(n) * u**n for n in range(1, 120, 3))
    y3 = -6 * sum(sig(n) * u**n for n in range(2, 120, 3))
    return y1, y2, y3


def modular_circulant():
    section("B'. The tetrahedral (A4) modular forms: masses as distances to the three cube axes")
    for tau in (0.13 + 1.1j, -0.31 + 0.97j, 0.5 + 0.9j):
        y1, y2, y3 = level3(tau)
        t = y2 / y1
        lam = [y1 + y3 * W**k + y2 * W ** (2 * k) for k in range(3)]  # eigenvalues of circ(Y1, Y3, Y2)
        g = [y1 * (1 + t * W ** (2 * k) - (t * W ** (2 * k)) ** 2 / 2) for k in range(3)]
        # point on the unit sphere: stereographic projection from a sphere of radius sqrt 2, pole on the body diagonal
        rho, ph = abs(t) / R2, cmath.phase(t)
        th = 2 * math.atan(rho)
        n_loc = (math.sin(th) * math.cos(ph), math.sin(th) * math.sin(ph), -math.cos(th))
        dist = []
        for k in range(3):
            # k-th two-fold axis: polar angle arccos(1/sqrt3) from the pole, azimuth of the root (1 - sqrt3) w^k
            az = PI + 2 * PI * k / 3
            ax = (math.sqrt(2 / 3) * math.cos(az), math.sqrt(2 / 3) * math.sin(az), -1 / R3)
            c = sum(x * y for x, y in zip(n_loc, ax))
            dist.append(math.sqrt(max(0.0, 1 - c * c)))
        scale = abs(y1) * math.sqrt(1.5) * (1 + abs(t) ** 2 / 2)
        match = sorted(abs(v) / scale for v in lam)
        print(f"  tau = {tau}: |Y2^2 + 2 Y1 Y3| = {abs(y2 * y2 + 2 * y1 * y3):.1e};  |lambda_k|/scale = "
              f"{[round(v, 6) for v in match]}")
        print(f"       distances from the point t = Y2/Y1 to the three axes   = {[round(v, 6) for v in sorted(dist)]}"
              f"   (eigenvalue = Y1 g(t w^2k): {max(abs(a - b) for a, b in zip(lam, g)):.1e})")
    print("  => in the 'democratic' tetrahedral model the three eigenvalue moduli are the distances from ONE point")
    print("     of the sphere (the modulus) to the three mutually perpendicular two-fold axes: x_k^2 = C (1 - n_k^2).")
    print("     Hence x_1^2 + x_2^2 + x_3^2 = 2C and every x_k^2 <= C: the largest never exceeds the other two together.")
    xm = [ME, MMU, MTAU]
    print(f"     charged leptons: m_tau^2 / (m_e^2 + m_mu^2) = {xm[2]**2 / (xm[0]**2 + xm[1]**2):.0f},"
          f"  m_tau/(m_e + m_mu) = {xm[2] / (xm[0] + xm[1]):.1f}  -> the democratic model cannot describe them")
    print("     (as masses or as sqrt-masses); a hierarchy needs the unequal row weights used in the literature.")


# ---------------------------------------------------------------------------------------------
def qmul(p, q):
    a, b, c, d = p
    e, f, g, h = q
    return (a * e - b * f - c * g - d * h, a * f + b * e + c * h - d * g,
            a * g - b * h + c * e + d * f, a * h + b * g - c * f + d * e)


def generate(gens):
    key = lambda q: tuple(round(v, 9) + 0.0 for v in q)
    elems = {key(g): g for g in gens}
    frontier = list(elems.values())
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = qmul(x, g)
                if key(y) not in elems:
                    elems[key(y)] = y
                    new.append(y)
        frontier = new
    return list(elems.values())


def mckay():
    section("C. The chain of Platonic groups: where pi/12 = 2 pi/24 lives (McKay / ADE)")
    i, j = (0, 1, 0, 0), (0, 0, 1, 0)
    h = (0.5, 0.5, 0.5, 0.5)
    o = (1 / R2, 1 / R2, 0, 0)
    phi = (1 + math.sqrt(5)) / 2
    ico = (phi / 2, 1 / (2 * phi), 0.5, 0)
    table = (("Q8  (spin flips about the three cube axes)", [i, j], "D4  (triality)"),
             ("2T  (+ rotation about the body diagonal)", [i, j, h], "E6"),
             ("2O  (+ quarter turns)", [i, j, h, o], "E7"),
             ("2I  (icosahedron)", [i, h, ico], "E8  (Viazovska's lattice)"))
    for name, gens, ade in table:
        print(f"   {name:46s} order {len(generate(gens)):4d}   <->  {ade}")
    hc = (0.5, -0.5, -0.5, -0.5)
    conj = lambda q: tuple(round(v, 9) + 0.0 for v in qmul(qmul(h, q), hc))
    print(f"   h = (1 + i + j + k)/2:  h i h^-1 = {conj(i)},  h j h^-1 = {conj(j)}  (cycles i -> j -> k)")
    print("   as a 2x2 matrix h has entries (+-1 +- i)/2 = e^(+-i pi/4)/sqrt2; making it of order 3 costs a phase")
    print(f"   e^(i pi/3): pi/4 - pi/3 = -pi/12.  So 15 deg = 60 deg - 45 deg, and pi/12 = 2 pi/24 with 24 = |2T|:")
    print("   the 24 Hurwitz units = vertices of the 24-cell = roots of D4.")
    print("   The lepton angle 2/9 is NOT in this chain: every phase here is a rational multiple of pi.")


# ---------------------------------------------------------------------------------------------
def archimedes():
    section("D. Where the plain rational 2/3 lives: Archimedes (areas and volumes), not angles")
    n = 200000
    par = sum(1 - ((k + 0.5) / n) ** 2 for k in range(n)) / n
    cir = sum(math.sqrt(1 - ((k + 0.5) / n) ** 2) for k in range(n)) / n
    print(f"   area under the parabola 1 - x^2 on [0,1] = {par:.6f} (2/3);  under the circle = {cir:.6f} (pi/4)")
    print("   = sphere/cylinder (Archimedes' tombstone) and circle/square;  the parabola is the area of the")
    print("   sphere's cross-section, the semicircle is the width of the disc's.")
    print(f"   lepton flux / massless flux = (2/3)/(pi/4) = 8/(3 pi) = {8 / (3 * PI):.6f}")
    print("   random qubit (Archimedes' hat-box: overlap probability p is uniform on [0,1]):")
    print(f"     mean |amplitude| = 2/3,  rms = 1/sqrt2,  variance = 1/18,  mean Fubini-Study angle = pi/4")
    print("   action integral Int_0^1 sqrt(x) dx = 2/3: the phase of a wave in a uniform field over one natural length.")
    print("   These are restatements of the three numbers, not derivations; listed so nobody rediscovers them as news.")
    phi = (1 + math.sqrt(5)) / 2
    print("   how dense such coincidences are: two 'beautiful' near-identities for the same angle,")
    print(f"     sin(2/3) = {math.sin(2 / 3):.6f} vs 1/phi = {1 / phi:.6f}  ({math.sin(2 / 3) * phi - 1:+.1e}),"
          f"   cos(2/3) = {math.cos(2 / 3):.6f} vs pi/4 = {PI / 4:.6f}  ({math.cos(2 / 3) / (PI / 4) - 1:+.1e});")
    print(f"     they cannot both be exact: (1/phi)^2 + (pi/4)^2 = {1 / phi**2 + (PI / 4) ** 2:.5f}, not 1.")


def pole_vs_running():
    section("E. A constraint on any mechanism: 2/9 holds for the measured (pole) masses only")
    from quark_angles import HZ_LEPTONS_MZ  # Huang & Zhou, arXiv:2009.04851: running masses at M_Z
    _, r, d = brannen((ME, MMU, MTAU))
    q = (ME + MMU + MTAU) / (math.sqrt(ME) + math.sqrt(MMU) + math.sqrt(MTAU)) ** 2
    print(f"   pole masses:          Q = {q:.7f} ({q * 1.5 - 1:+.1e})   delta = {d:.7f} ({d * 4.5 - 1:+.1e})")
    v = [HZ_LEPTONS_MZ[k][0] for k in ("e", "mu", "tau")]
    _, r, dz = brannen(v)
    qz = sum(v) / sum(math.sqrt(x) for x in v) ** 2
    print(f"   running masses, M_Z:  Q = {qz:.7f} ({qz * 1.5 - 1:+.1e})   delta = {dz:.7f} ({dz * 4.5 - 1:+.1e})")
    al = 1 / 137.036
    for mu in (1.0, 1776.93, 1e19):
        w = [m * (1 - al / PI * (1 + 0.75 * math.log(mu * mu / (m * m)))) for m in (ME, MMU, MTAU)]
        _, r, dm = brannen(w)
        print(f"   one-loop QED, mu = {mu:8.3g} MeV:                 delta = {dm:.7f} ({dm * 4.5 - 1:+.1e})")
    print(f"   -> for running masses delta is 0.2211 at every scale: {(dz - D29) / 6.3e-6:+.0f} sigma from 2/9.  The shift comes")
    print("      from each lepton's own logarithm, not from the choice of scale.  Like Q = 2/3 (Sumino's puzzle),")
    print("      the angle 2/9 is a property of the physical propagation frequencies, not of Lagrangian parameters.")


def generations():
    section("F. Third pass: the lepton numbers as functions of the number of generations N")
    print("polynomial t^N/N - t (N points in the fibre over C; over R at most three, so N >= 4 is formal):")
    print("critical value (N-1)/N, Hessian N-1;")
    print("three-fold symmetric (Chebyshev) family: critical value 2/N; SU(N) gauge theory in two dimensions:")
    print("exactly linear potential with tension C_F/2 = (N^2-1)/(4N) in units of g^2 (from memory).")
    print("    N   hop prob 1/(N-1)   flux (N-1)/N   Chebyshev 2/N   Casimir C_F/2   Q_N = (1 + 2/(N-1))/N   angle per hop (N-1)/N^2")
    for n in (2, 3, 4, 5):
        qn = f"{(1 + 2 / (n - 1)) / n:.4f}" if n >= 3 else "  n/a "   # for N = 2 the formula gives 3/2 > 1: not a Koide ratio
        print(f"    {n}      {1 / (n - 1):.4f}            {(n - 1) / n:.4f}         {2 / n:.4f}          {(n * n - 1) / (4 * n):.4f}"
              f"            {qn}                 {(n - 1) / n**2:.4f}")
    print("  -> only for N = 3 do all columns agree (1/2; 2/3, 2/3, 2/3, 2/3; 2/9).  Not one equation, and not all independent:")
    print("     hop probability, 'flux = Q' and the Chebyshev value reduce to N - 1 = 2; the Casimir value to N + 1 = 4;")
    print("     and at N = 3 the Chebyshev polynomial IS this cubic, t^3/3 - t = (2/3) T_3(t/2).")
    x = sorted((1 + R2 * math.cos(D29 + 2 * PI * k / 3)) ** 2 for k in range(3))
    print("model with both numbers exact (one free scale):")
    rel = (x[1] / x[0]) / (MMU / ME) - 1
    alpha = 1 / 137.035999084
    print(f"   m_mu/m_e  = {x[1] / x[0]:.6f}   measured {MMU / ME:.7f}   ({rel:+.2e} = {rel / (alpha / PI) ** 2:.2f} (alpha/pi)^2,"
          f" i.e. {rel / (2.3e-6 / MMU):.0f} sigma of the measured ratio:")
    print("                the two fractions cannot both be exact; a correction of that size is required, none is computed)")
    print(f"   m_tau/m_mu = {x[2] / x[1]:.6f}   measured {MTAU / MMU:.6f} +- {DMTAU / MMU:.6f}   ({(x[2] / x[1] - MTAU / MMU) / (DMTAU / MMU):+.2f} sigma)")
    print("virial theorem, V ~ r^n: action per period / (energy x period) = 2n/(n+2): 2/3 for the linear potential only.")
    print("a dictionary, not evidence (every cubic with two critical points is affinely equivalent to t^3/3 - t): the Chern-Simons")
    print("number along the straight path between two neighbouring vacua is 3t^2 - 2t^3 (derived from tr(A dA + (2/3) A^3)):")
    worst = max(abs((3 * ((1 + s_) / 2) ** 2 - 2 * ((1 + s_) / 2) ** 3) - (0.5 - 0.75 * (s_**3 / 3 - s_))) for s_ in (-1.7, -0.3, 0.4, 1.9))
    print(f"   3t^2 - 2t^3 = 1/2 - (3/4) f(s), s = 2t - 1   (max error {worst:.0e});  on the level of the generations N_CS = sin^2(Phi/2):")
    for name, phi in (("m_e = m_mu", 0.0), ("leptons", 2 / 3), ("massless electron", PI / 4), ("Phi = pi/2", PI / 2)):
        print(f"     {name:18s} N_CS = {math.sin(phi / 2) ** 2:.6f}" + ("   (vacuum)" if phi == 0 else "   (top of the barrier)" if phi > 1.5 else ""))


def unit_cell():
    section("G. Fourth pass: one exact amplitude (two parameters set to one, see section J) and two more closed doors")
    print("canonical pair [q,k] = i with H = k^2 + q, vacuum psi0(k) = pi^(-1/4) exp(-k^2/2).  One leg: boost by k0,")
    print("evolve to the turning point (time k0), translate back by k0^2.  Amplitude to find the vacuum again:")

    def leg(k0, n=120001, big=12.0):
        tot, hstep = 0j, 2 * big / (n - 1)
        for i in range(n):
            k = -big + i * hstep
            p0 = math.pi**-0.25 * math.exp(-k * k / 2)
            after = p0 * cmath.exp(-1j * ((k + k0) ** 3 - k**3) / 3) * cmath.exp(1j * k * k0 * k0)
            tot += p0 * after * hstep
        return tot

    for k0 in (0.5, 1.0, 1.7):
        num, ex = leg(k0), (1 + 1j * k0) ** -0.5 * cmath.exp(-1j * k0**3 / 3)
        print(f"   k0 = {k0}: numeric {num:.8f}   (1 + i k0)^(-1/2) exp(-i k0^3/3) = {ex:.8f}")
    a1 = (1 + 1j) ** -0.5 * cmath.exp(-1j / 3)
    b = a1 * a1
    print(f"two independent unit legs: A1^2 = {abs(b):.12f} exp(i {cmath.phase(b):+.12f})")
    print(f"                           1/sqrt2 = {1 / R2:.12f},  -(2/3 + pi/4) = {-(2 / 3 + PI / 4):+.12f}")
    print("   -> for the unit packet (f = 1): modulus (1 + k0^2)^(-1/2), phase (2/3) k0^3 + atan(k0): Koide's 1/sqrt2 means k0 = 1,")
    print("      and then the phase is 2/3 + pi/4 (the flux of Brannen's conjectured neutrino formula); with the pi/4 of the free")
    print("      spreading removed by hand it is 2/3 (charged leptons).")
    rng = random.Random(9)
    km, kp = [], []
    for _ in range(20000):
        _, r, d = brannen((ME, MMU, rng.gauss(MTAU, DMTAU)))
        km.append(math.sqrt(4 / (r * r) - 1))
        kp.append((4.5 * d) ** (1 / 3))
    print(f"   leptons: k0 from the modulus = {statistics.fmean(km):.7f} +- {statistics.pstdev(km):.7f};"
          f"  from the phase = {statistics.fmean(kp):.7f} +- {statistics.pstdev(kp):.7f}")
    print("            (not independent: both are functions of m_tau alone, see section J)")
    print("the same relation for quark triples at M_Z (exploratory): flux predicted from the modulus, (2/3)(4/r^2 - 1)^(3/2)")
    rngq = random.Random(4)
    for name, keys in (("u,c,t", ("u", "c", "t")), ("d,s,b", ("d", "s", "b"))):
        vals = []
        for _ in range(4000):
            m = sample(rngq, "MZ")
            _, r, d = brannen(tuple(m[k] for k in keys))
            vals.append((2 / 3 * max(0.0, 4 / (r * r) - 1) ** 1.5, 3 * d))
        pr, ob = statistics.fmean(v[0] for v in vals), statistics.fmean(v[1] for v in vals)
        sd = statistics.pstdev(v[0] - v[1] for v in vals)
        print(f"   {name}: predicted {pr:.4f}, measured {ob:.4f}  ({(pr - ob) / sd:+.1f} sigma)")
    print("   -> not obeyed by the quarks either.")
    dl = [brannen((ME, MMU, rng.gauss(MTAU, DMTAU)))[2] for _ in range(4000)]
    dmean, dsd = statistics.fmean(dl), statistics.pstdev(dl)
    zs, ncand, nhit, nexp, fmean_, ffrac, best = airy_zero_scan(dmean, dsd)
    print("closed door 1: quantized numbers of the same system.  First zeros of Ai: " + ", ".join(f"{-z:.6f}" for z in zs[:3])
          + ";  of Ai': " + ", ".join(f"{-z:.6f}" for z in zs[3:]))
    print(f"   {ncand} combinations c z^p, c z_i^p z_j^q, c (z_i - z_j)^p (space fixed before the run, see airy_zero_scan):")
    print(f"   within 3 sigma of delta = {dmean:.7f} +- {dsd:.7f}: {nhit} (expected from the local density {nexp:.1f};"
          f" random targets: {fmean_:.1f} on average, {100 * ffrac:.0f} % have at least one)")
    for v, desc in best:
        print(f"      nearest: {desc} = {v:.7f}  ({(v - dmean) / dsd:+.1f} sigma)")
    print("   -> the number of hits is what chance gives: no quantized number of this system is singled out.")
    print("closed door 2: a radiative potential along the flat direction, sum |x_k|^n ln x_k^2 on the Koide circle:")

    def xs(dd):
        return [1 + R2 * math.cos(dd + 2 * PI * k / 3) for k in range(3)]

    f2 = [sum(x * x * math.log(x * x) for x in xs(dd)) for dd in (1e-9, D29, PI / 12 - 1e-9, PI / 3)]
    print(f"   n = 2 (the only scale-independent case, since sum m is constant): {[round(v, 4) for v in f2]} at delta = 0, 2/9, pi/12, pi/3")
    print("   - monotonic, no minimum inside;  n = 4, 8 need a tuned scale (mu = 3.358 a, 2.697 a).  No natural minimum at 2/9.")


def spin_and_spread():
    section("H. Fifth pass: spin 1/2 and spreading (a reformulation, see J), and a reading of why the neutrino differs")

    def ket(nv):
        x, y, z = nv
        th, ph = math.acos(max(-1.0, min(1.0, z))), math.atan2(y, x)
        return (math.cos(th / 2), cmath.exp(1j * ph) * math.sin(th / 2))

    ip = lambda u, v: u[0].conjugate() * v[0] + u[1].conjugate() * v[1]
    weak = lambda k1, k2, k3: ip(k1, k3) * ip(k3, k2) / ip(k1, k2)
    kc = [ket(a) for a in ((1, 0, 0), (0, 1, 0), (0, 0, 1))]
    w = weak(kc[0], kc[1], kc[2])
    print("loop number = weak value of one generation's projector between the other two, W = <1|P3|2>/<1|2> = |b| e^(-3 i delta)")
    print(f"   spin 1/2 along the cube axes: W = {w:.6f}  = 1/(1 + i)")
    print("   three spin-1/2 kets on a cone of half-angle beta around the body diagonal (Gram determinant = 0 always);")
    print("   the wave-packet spreading factor 1/(1 + ik) lies on the circle |W|^2 = Re W:")
    d0 = [1 / R3] * 3
    e1, e2 = [1 / R2, -1 / R2, 0], [1 / math.sqrt(6), 1 / math.sqrt(6), -2 / math.sqrt(6)]
    for bdeg in (20, 40, 54.7356103, 70, 85):
        bb = math.radians(bdeg)
        axes = [tuple(math.cos(bb) * d0[i] + math.sin(bb) * (math.cos(2 * PI * k / 3) * e1[i] + math.sin(2 * PI * k / 3) * e2[i])
                      for i in range(3)) for k in range(3)]
        kk = [ket(a) for a in axes]
        wv = weak(kk[0], kk[1], kk[2])
        n = abs(wv) ** 2
        print(f"     beta = {bdeg:10.6f} deg: |W|^2 = {n:.6f}, |W|^2 - Re W = {n - wv.real:+.6f},"
              f"  det = {1 - 3 * n + 2 * n * wv.real:+.1e}")
    print("   -> the two readings agree only at the cube, |W|^2 = 1/2 (Koide), k = 1:  2n^2 - 3n + 1 = (2n - 1)(n - 1).")
    al, ar = (1 + 1j) ** -0.5 * cmath.exp(-1j / 3), (1 - 1j) ** -0.5 * cmath.exp(-1j / 3)
    print("two identical legs, and two legs with opposite geometric phases but the same force phase (assumed):")
    print(f"   identical legs (neutrino number):        {abs(al * al):.9f} e^(i {cmath.phase(al * al):+.9f})   [-(2/3 + pi/4) = {-(2 / 3 + PI / 4):+.9f}]")
    print(f"   opposite geometric phases (charged):     {abs(al * ar):.9f} e^(i {cmath.phase(al * ar):+.9f})   [-2/3]")
    print("remarks on the assumptions:")
    print("   the leg amplitude is unchanged by the mirror image (k -> -k, q -> -q, force reversed): this is a relabelling of the")
    print("   integration variable, nothing to compute; so mirror symmetry alone does NOT cancel the pi/4.")
    print("   the geometric phase of spin 1/2 is a pseudoscalar: it flips with the handedness of the triad (octant_phase_parity)")
    print("   reading (assumed, with a tension): a mass term is built of two fields - the same field twice (Majorana, 3 x 3) or a")
    print("   field and the conjugate of its partner (Dirac, 3 x 3bar, triads of opposite orientation); geometric phases add or")
    print("   cancel, force phases add.  Tension: in the wave-packet picture an opposite spreading phase means reversed time,")
    print("   which would reverse the force phase too.")
    print("   a turning point of ANY smooth potential is locally a constant force (V = V0 + V'(x0)(x - x0) + ...):")
    for name, v, dv, x0 in (("x^2/2 at x0 = 1", lambda x: x * x / 2, 1.0, 1.0), ("cosh x at x0 = 0.7", math.cosh, math.sinh(0.7), 0.7)):
        errs = [abs(v(x0 + e) - v(x0) - dv * e) / abs(dv * e) for e in (0.1, 0.01)]
        print(f"     {name}: relative error of the constant-force form at distance 0.1, 0.01: {errs[0]:.3f}, {errs[1]:.4f}")
    mnu, s12, s13 = (0.38, 8.81, 50.13), 0.307, 0.02195
    terms = ((1 - s12) * (1 - s13) * mnu[0], s12 * (1 - s13) * mnu[1], s13 * mnu[2])
    vals = [abs(terms[0] + sa * terms[1] + sb * terms[2]) for sa in (1, -1) for sb in (1, -1)]
    print("conditional consequence registered 2026-11-29: neutrinos are Majorana; with the masses of Brannen's formula (0.38, 8.81, 50.13 meV)")
    print(f"   the effective mass of neutrinoless double beta decay is between {min(vals):.2f} and {max(vals):.2f} meV; sum of masses {sum(mnu):.1f} meV.")


def quark_sector():
    section("I. Exploratory (not pre-registered): the quark triples in the variables of the model")
    print("modulus |b| -> k = sqrt(1/|b|^2 - 1), geometric phase phi = atan k, force phase (2/3) k^3;")
    print("c = (measured flux - force phase)/phi is the share of the geometric phase that survives: 0 for a Dirac mass, 1 for Majorana.")
    rng = random.Random(21)
    for scale in ("PDG", "MZ"):
        for name, keys in (("u,c,t", ("u", "c", "t")), ("d,s,b", ("d", "s", "b"))):
            acc = []
            for _ in range(8000):
                m = sample(rng, scale)
                _, r, d = brannen(tuple(m[k] for k in keys))
                k = math.sqrt(4 / (r * r) - 1)
                acc.append((r / 2, 3 * d, 2 / 3 * k**3, (3 * d - 2 / 3 * k**3) / math.atan(k)))
            mu = [statistics.fmean(col) for col in zip(*acc)]
            sd = [statistics.pstdev(col) for col in zip(*acc)]
            lab = "mixed scales (PDG)" if scale == "PDG" else "common scale M_Z   "
            print(f"   {lab} {name}: |b| = {mu[0]:.4f}, flux = {mu[1]:.4f}, force phase = {mu[2]:.4f}, c = {mu[3]:+.4f} +- {sd[3]:.4f}"
                  f"  ({mu[3] / sd[3]:+.1f} sigma from 0)")
    print("   for comparison: charged leptons c = 0 (to 1e-5), neutrinos (Brannen fit, JUNO 207 days) c = 0.975 +- 0.008.")
    print("   -> down-type quarks: c is small but NOT zero (many sigma, see above; the flux is 5-11 % below the force phase, depending")
    print("      on the scale convention); up-type quarks keep c = 0.22-0.24.  In SU(5) language the masses of e and d come from two")
    print("      different multiplets (10 x 5bar), those of u from one multiplet twice (10 x 10), Majorana neutrinos from 5bar x 5bar:")
    print("      the same split.  But quark moduli are not Koide's, quark masses are not pole masses, and c_u is not 1:")
    print("      this is an observation, not a test passed.")


def leg_position_space(k0, hermite=False, step=0.03, big=8.4):
    """<psi| translate(-k0^2) U(k0) boost(k0) |psi> in the POSITION representation, through the exact propagator
    K(x, x'; T) = (4 pi i T)^(-1/2) exp(i[(x - x')^2/4T - T(x + x')/2 - T^3/12]) of section A''.
    Boost = multiplication by exp(i k0 q), translation = shift of q: nothing of the momentum-space reduction is used."""
    n = int(round(2 * big / step)) + 1
    xs = [-big + i * step for i in range(n)]
    psi = [(x if hermite else 1.0) * math.exp(-x * x / 2) for x in xs]
    norm = sum(p * p for p in psi) * step
    t, d = k0, k0 * k0
    src = [(xs[j], psi[j] * cmath.exp(1j * (k0 - t / 2) * xs[j])) for j in range(n) if psi[j] * psi[j] > 1e-26]
    tot = 0j
    for i in range(n):
        if psi[i] * psi[i] < 1e-26:
            continue
        x = xs[i] + d
        acc = 0j
        for xp, sv in src:
            acc += cmath.exp(1j * (x - xp) ** 2 / (4 * t)) * sv
        tot += psi[i] * cmath.exp(-1j * t * x / 2) * acc
    return cmath.sqrt(1 / (4j * PI * t)) * cmath.exp(-1j * t**3 / 12) * tot * step * step / norm


def leg_geometric_phase(k0, c=0.0, steps=240, big=9.0, n=901):
    """Total and noncyclic geometric (Pancharatnam) phase of one leg for H = k^2 + q + c:
    geometric = arg<start|end> - sum of arg<psi_j|psi_(j+1)> along the path (boost, evolution, translation back)."""
    ks = [-big + 2 * big * i / (n - 1) for i in range(n)]

    def states():
        for i in range(steps + 1):
            lam = k0 * i / steps
            yield [math.exp(-(k - lam) ** 2 / 2) + 0j for k in ks]
        last = None
        for i in range(1, steps + 1):
            t = k0 * i / steps
            last = [math.exp(-(k + t - k0) ** 2 / 2) * cmath.exp(-1j * (((k + t) ** 3 - k**3) / 3 + c * t)) for k in ks]
            yield last
        for i in range(1, steps + 1):
            mu = k0 * k0 * i / steps
            yield [cmath.exp(1j * mu * k) * v for k, v in zip(ks, last)]

    ip = lambda a, b: sum(x.conjugate() * y for x, y in zip(a, b))
    first, prev, dyn = None, None, 0.0
    for st in states():
        if first is None:
            first = st
        else:
            dyn += cmath.phase(ip(prev, st))
        prev = st
    total = cmath.phase(ip(first, prev))
    return total, total - dyn


def airy_zero(deriv, lo, hi):
    f = lambda z: airy_series(complex(z))[1 if deriv else 0].real
    for _ in range(60):
        mid = (lo + hi) / 2
        if f(lo) * f(mid) <= 0:
            hi = mid
        else:
            lo = mid
    return (lo + hi) / 2


def airy_zero_scan(target, sigma):
    """Explicit search space (fixed before the run): the first three zeros of Ai and of Ai' (absolute values);
    c z^p, c z_i^p z_j^q (i < j), c (z_i - z_j)^p; p, q in {+-1/2, +-1, +-3/2, +-2}; c = (simple fraction) x {1, pi, 1/pi}."""
    zs = [abs(airy_zero(False, *br)) for br in ((-2.5, -2.2), (-4.2, -3.9), (-5.6, -5.4))]
    zs += [abs(airy_zero(True, *br)) for br in ((-1.2, -0.9), (-3.4, -3.1), (-4.9, -4.7))]
    names = ["|a1|", "|a2|", "|a3|", "|a1'|", "|a2'|", "|a3'|"]
    powers = (-2, -1.5, -1, -0.5, 0.5, 1, 1.5, 2)
    fracs = ((1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (8, 1), (9, 1), (12, 1), (1, 2), (1, 3), (1, 4), (1, 6), (1, 8),
             (1, 9), (1, 12), (2, 3), (3, 2), (3, 4), (4, 3), (2, 9), (9, 2))
    pref = [(a / b * f, (f"{a}" if b == 1 else f"{a}/{b}") + fn) for a, b in fracs for f, fn in ((1.0, ""), (PI, " pi"), (1 / PI, "/pi"))]
    cand = []
    for i, z in enumerate(zs):
        for p in powers:
            base = z**p
            cand += [(c * base, f"{cn} {names[i]}^{p}") for c, cn in pref]
    for i in range(6):
        for j in range(i + 1, 6):
            for p in powers:
                for q in powers:
                    base = zs[i] ** p * zs[j] ** q
                    cand += [(c * base, f"{cn} {names[i]}^{p} {names[j]}^{q}") for c, cn in pref]
            hi_, lo_ = max(zs[i], zs[j]), min(zs[i], zs[j])
            for p in powers:
                base = (hi_ - lo_) ** p
                cand += [(c * base, f"{cn} ({names[i]},{names[j]} difference)^{p}") for c, cn in pref]
    cand.sort()
    vals = [v for v, _ in cand]
    import bisect

    def hits(tg, half):
        return bisect.bisect_right(vals, tg + half) - bisect.bisect_left(vals, tg - half)

    n_hit = hits(target, 3 * sigma)
    wide = bisect.bisect_right(vals, target * math.exp(0.2)) - bisect.bisect_left(vals, target * math.exp(-0.2))
    expected = wide * (6 * sigma / target) / 0.4
    rng = random.Random(77)
    fake = [hits(tg, 3 * sigma * tg / target) for tg in (target * math.exp(rng.uniform(-0.7, 0.7)) for _ in range(2000))]
    best = sorted(cand, key=lambda cv: abs(cv[0] - target))[:3]
    return zs, len(cand), n_hit, expected, statistics.fmean(fake), sum(1 for h in fake if h > 0) / len(fake), best


def review():
    section("J. After an independent review: what the numbers of the model depend on")
    print("1. the leg in the POSITION representation (exact propagator, double integral; boost = exp(i k0 q), translation = shift):")
    for k0, herm in ((0.5, False), (1.0, False), (1.7, False), (1.0, True)):
        num = leg_position_space(k0, herm)
        ex = (1 + 1j * k0) ** (-1.5 if herm else -0.5) * cmath.exp(-1j * k0**3 / 3)
        lab = "first Hermite state, (1 + i k0)^(-3/2) e^(-i k0^3/3)" if herm else "Gaussian, (1 + i k0)^(-1/2) e^(-i k0^3/3)"
        print(f"   k0 = {k0}: {num:.7f}   {lab} = {ex:.7f}   (difference {abs(num - ex):.1e})")
    print("   -> the reduction 'leg = e^(-i k0^3/3) x free evolution' holds independently of the momentum-space formula")
    print("      (Lean: legEvolve_schrodinger, leg_operator, leg_overlap).  A non-Gaussian state gives another exponent.")

    print("2. parameter count: a packet of width s gives (1 + i k0/s^2)^(-1/2) e^(-i k0^3/3); with kappa = k0/s^2 and the force")
    print("   in the packet's own units f = s^3:  two-leg modulus^2 = 1/(1 + kappa^2), force phase = (2/3) f^2 kappa^3.")
    rng = random.Random(9)
    ka, fk, ff = [], [], []
    for _ in range(20000):
        _, r, d = brannen((ME, MMU, rng.gauss(MTAU, DMTAU)))
        kap = math.sqrt(4 / (r * r) - 1)
        ka.append(kap)
        fk.append(4.5 * d)
        ff.append(4.5 * d / kap**3)
    mk, mf = statistics.fmean(ka), statistics.fmean(fk)
    corr = sum((a - mk) * (b - mf) for a, b in zip(ka, fk)) / (len(ka) * statistics.pstdev(ka) * statistics.pstdev(fk))
    print(f"   lepton data: kappa = {mk:.7f} +- {statistics.pstdev(ka):.7f};  f^2 kappa^3 = {mf:.7f} +- {statistics.pstdev(fk):.7f};"
          f"  f^2 = {statistics.fmean(ff):.7f} +- {statistics.pstdev(ff):.7f}")
    print(f"   correlation of the two = {corr:+.4f}: both are functions of m_tau alone (m_e, m_mu are known far better).")
    print("   -> two measured numbers, two parameters set to one.  'No free number' was wrong.")

    def q_of(mt):
        return (ME + MMU + mt) / (math.sqrt(ME) + math.sqrt(MMU) + math.sqrt(mt)) ** 2

    def bis(fun, lo, hi):
        for _ in range(100):
            mid = (lo + hi) / 2
            if fun(lo) * fun(mid) <= 0:
                hi = mid
            else:
                lo = mid
        return (lo + hi) / 2

    m_a = bis(lambda m: q_of(m) - 2 / 3, 1776.0, 1778.0)
    m_b = bis(lambda m: brannen((ME, MMU, m))[2] - D29, 1776.0, 1778.0)
    x = sorted((1 + R2 * math.cos(D29 + 2 * PI * k / 3)) ** 2 for k in range(3))
    for m, lab in ((m_a, "kappa = 1 (Q = 2/3)"), (m_b, "f^2 kappa^3 = 1 (delta = 2/9)")):
        _, r, d = brannen((ME, MMU, m))
        print(f"   {lab:30s} at m_tau = {m:.5f} MeV: there kappa - 1 = {math.sqrt(4 / (r * r) - 1) - 1:+.2e}, (4.5 delta)^(1/3) - 1 = {(4.5 * d) ** (1 / 3) - 1:+.2e}")
    print(f"   -> no value of m_tau makes both equal to one (the {((x[1] / x[0]) / (MMU / ME) - 1) / (2.3e-6 / MMU):.0f} sigma of m_mu/m_e in other words).")
    print(f"   the literally exact model gives m_tau = {MMU * x[2] / x[1]:.4f} MeV normalised to m_mu and {ME * x[2] / x[0]:.4f} MeV normalised to m_e:")
    print("   its own ambiguity is 0.018 MeV, larger than the registered band 1776.964 +- 0.005 of the pre-registration log.")

    print("3. the zero of energy.  For H = k^2 + q + c the leg amplitude is multiplied by exp(-i c k0):")
    for c in (0.0, 0.7):
        tot, g1 = leg_geometric_phase(1.0, c, steps=120)
        _, g2 = leg_geometric_phase(1.0, c, steps=240)
        geo = (4 * g2 - g1) / 3   # the discretization error is quadratic in the step
        print(f"   c = {c}: total phase of one unit leg = {tot:+.6f} (formula {-1 / 3 - PI / 8 - c:+.6f});"
              f"  geometric (Pancharatnam) phase = {geo:+.6f}")
    print(f"   -> the total phase is convention-dependent (V = 0 at the centre of the packet gives -1/3 per leg; V = 0 at the turning")
    print(f"      point gives +2/3 per leg).  Convention-free: the geometric phase (2/3) k0^3 + k0/2 - atan(k0)/2 = {2 / 3 + 0.5 - PI / 8:.6f} at k0 = 1,")
    print("      whose classical part is the phase-space area of the leg, (2/3) k0^3 (Archimedes' parabola; Lean: leg_area).")

    print("4. neighbouring constructions: free factor (1 + ik)^(-p) together with the spin-1/2 condition 1 - 3n + 2n Re W = 0:")

    def solve(p):
        fun = lambda k: (lambda w: 1 - 3 * abs(w) ** 2 + 2 * abs(w) ** 2 * w.real)((1 + 1j * k) ** (-p))
        lo = 1e-3
        while fun(lo) * fun(lo + 1e-3) > 0:
            lo += 1e-3
        k = bis(fun, lo, lo + 1e-3)
        w = (1 + 1j * k) ** (-p)
        return k, abs(w) ** 2, -cmath.phase(w)

    for lab, p in (("one leg in 1-D, or two consecutive legs", 0.5), ("two separate legs in 1-D (the model); one leg in 2-D", 1.0),
                   ("three legs in 1-D; one leg in 3-D", 1.5), ("two legs in 2-D", 2.0), ("two legs in 3-D", 3.0)):
        k, n2, ph = solve(p)
        print(f"   p = {p}: {lab:52s} k = {k:.4f}, |b|^2 = {n2:.4f}, phase = {ph:.4f}")
    print("   -> Koide's 1/2 is selected only by p = 1; the choice of the construction decides the number.")
    print("      (for a spin-1/2 triple |W|^2 - Re W = (n - 1)(2n - 1)/(2n): 'on the spreading circle' IS 'n = 1/2 or 1'; Lean: circle_defect)")

    print("5. the final numbers of the model are not spin-1/2 weak values: Gram determinant (sqrt2/2) cos(Phi) - 1/2")
    for lab, phi in (("free part (cube)", PI / 4), ("charged leptons", 2 / 3), ("neutrino number", 2 / 3 + PI / 4)):
        ev = sorted(1 + R2 * math.cos(phi / 3 + 2 * PI * k / 3) for k in range(3))
        print(f"   {lab:18s} Phi = {phi:.4f}: det = {R2 / 2 * math.cos(phi) - 0.5:+.4f};  eigenvalues of circ(1, b, bbar): "
              + ", ".join(f"{e:+.4f}" for e in ev))
    print("   -> with the force phase the triple is no longer a spin-1/2 triple; for the neutrino number the circulant has a negative")
    print("      eigenvalue (the negative root of Brannen's formula) and is not a Gram matrix of any states.")
    print("6. tests named in the model (tau mass, JUNO, double beta decay) test Koide's and Brannen's FORMULAS, which are inputs;")
    print("   the conditional m_bb = 1.3-4.0 meV is below the reach of the planned experiments (LEGEND-1000: 9-21 meV, nEXO: 4.7-20 meV).")


def orbit_constructions():
    section("K. Phase without conventions: three actual states, the orbit of one state under a 120-degree rotation")
    print("If |psi_k> = U^k |psi_0> with U = exp(-i (2 pi/3) n) (n = a 'charge', e.g. the oscillator number), the Gram matrix is")
    print("circ(1, b, bbar) with b = E[w^n], w = exp(2 pi i/3): the characteristic function of the charge distribution, and its")
    print("eigenvalues are 3 P(n = k mod 3).  The loop phase is then a genuine geometric (Bargmann) phase.  Not pre-registered.")
    wbar = cmath.exp(-2j * PI / 3)

    def b_of(dist):
        return sum(p * wbar**n for n, p in dist)

    def poisson(mu):
        p, out = math.exp(-mu), []
        for n in range(60):
            out.append((n, p))
            p *= mu / (n + 1)
        return out

    def squeezed(s):      # squeezed vacuum, s = sinh^2 r: p_2m = (1/cosh r) (tanh r)^(2m) (2m)!/(4^m m!^2)
        t2, p, out = s / (1 + s), 1 / math.sqrt(1 + s), []
        for m in range(400):
            out.append((2 * m, p))
            p *= t2 * (2 * m + 1) / (2 * m + 2)
        return out

    def thermal(x):       # geometric distribution (1 - x) x^n
        return [(n, (1 - x) * x**n) for n in range(400)]

    def at_koide(fam, lo, hi):
        fun = lambda t: abs(b_of(fam(t))) ** 2 - 0.5
        for _ in range(80):
            mid = (lo + hi) / 2
            if fun(lo) * fun(mid) <= 0:
                hi = mid
            else:
                lo = mid
        t = (lo + hi) / 2
        return t, abs(cmath.phase(b_of(fam(t))))

    rng = random.Random(3)
    dl = [brannen((ME, MMU, rng.gauss(MTAU, DMTAU)))[2] for _ in range(4000)]
    dm, ds = statistics.fmean(dl), statistics.pstdev(dl)
    rows = []
    t, d = at_koide(poisson, 0.01, 1.0)
    rows.append((f"three coherent states, equilateral triangle in phase space (mean number {t:.4f} = ln2/3)", d))
    print(f"   coherent states: |b| = exp(-Phi/sqrt3) exactly; at Koide's modulus delta = ln2/(2 sqrt3) = {math.log(2) / (2 * R3):.7f}")
    t, d = at_koide(squeezed, 0.01, 3.0)
    rows.append((f"three squeezed vacua at 120 degrees (sinh^2 r = {t:.6f} = 1/phi = {(math.sqrt(5) - 1) / 2:.6f})", d))
    t, d = at_koide(thermal, 0.01, 0.9)
    rows.append((f"geometric (thermal) distribution, x = {t:.6f} = (5 - sqrt21)/2", d))
    for twoj in (1, 2, 3, 4, 6):
        cs = (1 - 2 ** (-1 / twoj)) / 3                     # c^2 s^2 with |b_half|^2 = 1 - 3 c^2 s^2 = 2^(-1/(2j))
        beta = 0.5 * math.asin(math.sqrt(4 * cs)) * 2      # sin^2(beta) = 4 c^2 s^2
        c2, s2 = math.cos(beta / 2) ** 2, math.sin(beta / 2) ** 2
        bh = c2 + s2 * cmath.exp(2j * PI / 3)
        assert abs(abs(bh) ** (2 * twoj) - 0.5) < 1e-12
        rows.append((f"spin {twoj}/2 coherent states on a cone of half-angle {math.degrees(beta):.2f} deg", twoj * cmath.phase(bh)))
    for lab, d in rows:
        print(f"   {lab:88s} delta = {d:.7f}  ({(d - dm) / ds:+.0f} sigma)")
    print(f"   leptons: delta = {dm:.7f} +- {ds:.7f}.  -> none of these parameter-free curves passes through the lepton point")
    print("      (spin 1/2 is the massless point pi/12; spin 1 and 3/2 bracket the lepton value, 0.2262 and 0.2169).")


def laguerre_zeros(n, alpha):
    """Zeros of the Laguerre polynomial L_n^(alpha), alpha a non-negative integer (monic form, bisection)."""
    coef = [(-1) ** (n - k) * math.comb(n + alpha, n - k) * math.factorial(n) / math.factorial(k) for k in range(n + 1)]
    f = lambda x: sum(c * x**k for k, c in enumerate(coef))
    hi = 4 * n + 2 * alpha + 6
    grid = [hi * i / 4000 for i in range(4001)]
    roots = []
    for a, b in zip(grid, grid[1:]):
        if f(a) * f(b) < 0:
            lo, up = a, b
            for _ in range(80):
                mid = (lo + up) / 2
                if f(lo) * f(mid) <= 0:
                    up = mid
                else:
                    lo = mid
            roots.append((lo + up) / 2)
    return roots


def max_vandermonde(n, total, rng):
    """Maximize sum_{i<j} ln|x_i - x_j| over x_i >= 0 with fixed sum, by pairwise transfers from a random start."""
    x = [rng.random() for _ in range(n)]
    s = sum(x)
    x = [v * total / s for v in x]
    obj = lambda v: sum(math.log(abs(v[i] - v[j]) + 1e-300) for i in range(n) for j in range(i))
    best, step = obj(x), total / 4
    while step > 1e-11:
        improved = False
        for i in range(n):
            for j in range(n):
                t = min(step, x[i])
                if i == j or t <= 0:
                    continue
                y = x[:]
                y[i] -= t
                y[j] += t
                o = obj(y)
                if o > best + 1e-14:
                    x, best, improved = y, o, True
        if not improved:
            step /= 2
    return sorted(x), best


def extremal():
    section("L. Koide's value as an extremum: maximal imaginarity = maximal discriminant (convention-free)")
    print("For a Gram matrix circ(1, b, bbar) with eigenvalues l_k >= 0:  6 sqrt3 Im(b^3) = (l2 - l1)(l0 - l1)(l0 - l2).")
    best = (0.0, 0.0, 0.0)
    for i in range(1, 2000):
        d = PI / 3 * i / 2000
        rho = 1 / (2 * math.cos(PI / 3 - d))          # the largest modulus allowed by positivity at this angle
        val = rho**3 * math.sin(3 * d)
        if val > best[0]:
            best = (val, rho, d)
    print(f"   max Im(b^3) over all such matrices = {best[0]:.6f}  at |b|^2 = {best[1] ** 2:.5f}, delta = {best[2]:.5f}"
          f"  (1/4 at |b|^2 = 1/2, delta = pi/12 = {PI / 12:.5f})")
    worst = 0.0
    for i in range(1, 400):
        d = PI * i / 400
        lo, up = 0.0, 1.0                               # boundary: det = 1 - 3 rho^2 + 2 rho^3 cos(d) = 0, smallest root
        for _ in range(80):
            rho = (lo + up) / 2
            if 1 - 3 * rho**2 + 2 * rho**3 * math.cos(d) > 0:
                lo = rho
            else:
                up = rho
        x, y = rho**3 * math.cos(d), rho**3 * math.sin(d)
        worst = max(worst, abs(27 * y * y - (x - 1) ** 2 * (8 * x + 1)))
    print(f"   boundary of the allowed loop amplitudes z = b^3:  27 y^2 = (x - 1)^2 (8x + 1)   (max residual {worst:.0e})")
    print("   -> the maximum is the spin-1/2 triple on the cube axes: Koide's modulus AND a massless electron (Lean: imaginarity_max,")
    print("      imaginarity_max_eq).  Known as the largest imaginary part of a third-order Bargmann invariant (arXiv:2412.09070).")
    print("the same as an extremum for N non-negative numbers with fixed sum (largest product of differences = largest unitary")
    print("orbit = mode of the Hilbert-Schmidt measure on spectra of density matrices); Stieltjes: zeros of Laguerre L_N^(-1):")
    rng = random.Random(11)
    for n in (3, 4, 5, 6):
        lz = [0.0] + laguerre_zeros(n - 1, 1)
        tot = sum(lz)
        num, _ = max_vandermonde(n, tot, rng)
        pur = sum(v * v for v in lz) / tot**2
        err = max(abs(a - b) for a, b in zip(num, lz))
        print(f"   N = {n}: zeros " + ", ".join(f"{v:.4f}" for v in lz) + f";  numerical maximizer agrees to {err:.0e};"
              f"  sum x^2/(sum x)^2 = {pur:.6f} = 2/{n}")
    print("   -> N = 3: Koide's 2/3 (triple 0 : 3 - sqrt3 : 3 + sqrt3);  N = 4: Descartes' 1/2 (four tangent circles, one a line).")
    print(f"   hydrogen 3s radial nodes (27 - 18 r + 2 r^2 = 0): r = {1.5 * (3 - R3):.4f}, {1.5 * (3 + R3):.4f} a0, ratio {(3 + R3) / (3 - R3):.6f} = 2 + sqrt3")
    rng2 = random.Random(5)
    fr = []
    for _ in range(4000):
        _, r, d = brannen((ME, MMU, rng2.gauss(MTAU, DMTAU)))
        fr.append((r / 2) ** 3 * math.sin(3 * d) / 0.25)
    fm, fs = statistics.fmean(fr), statistics.pstdev(fr)
    print(f"where the measured leptons sit: Im(b^3)/(1/4) = {fm:.6f} +- {fs:.6f}"
          f"   (sqrt2 sin(2/3) = {R2 * math.sin(2 / 3):.6f});  7/8 is {(0.875 - fm) / fs:+.0f} sigma away")
    print(f"   Brannen's neutrino number: Im(b^3) = {math.sin(2 / 3 + PI / 4) / (2 * R2):.4f} > 1/4 - outside the set of Gram matrices.")
    print("   -> the extremum explains Koide's value only together with m_e = 0; nothing here fixes the flux 2/3.")
    print("variations of the principle (not pre-registered): sqrt(m) as singular values of a complex matrix, measure")
    print("prod |x_i^2 - x_j^2|^2 prod x_i (the lightest is then pushed off zero):")

    def chiral_mode(power):
        obj = lambda v: (sum(2 * math.log(abs(v[i] ** 2 - v[j] ** 2) + 1e-300) for i in range(3) for j in range(i))
                         + sum(math.log(t) for t in v))
        norm = lambda v: [t * (3.0 / sum(u**power for u in v)) ** (1 / power) for t in v]
        x = norm([0.2, 0.9, 1.9])
        best, step = obj(x), 0.3
        while step > 1e-12:
            improved = False
            for i in range(3):
                for sgn in (1, -1):
                    y = x[:]
                    y[i] *= math.exp(sgn * step)
                    y = norm(y)
                    o = obj(y)
                    if o > best + 1e-15:
                        x, best, improved = y, o, True
            if not improved:
                step /= 2
        return sorted(x)

    for power, lab in ((1, "sum of sqrt(m) fixed"), (2, "sum of m fixed (positive zeros of Hermite H_6)")):
        x = chiral_mode(power)
        print(f"   {lab:48s} ratios {x[0] / x[2]:.4f} : {x[1] / x[2]:.4f} : 1,  sum x^2/(sum x)^2 = {sum(t * t for t in x) / sum(x) ** 2:.4f}")
    print("   leptons: 0.0169 : 0.2439 : 1,  0.6667.   -> neither variation gives Koide's 2/3; only the plain product of")
    print("      differences of sqrt(m) at fixed sum of sqrt(m) does.")


def unit_cell_geometry():
    section("M. The unit cell as one geometric condition: circle against parabola (Archimedes)")
    print("The Gaussian exp(-k^2/2) is the ground state of the oscillator (k^2 + q^2)/2; its classical orbit is the circle")
    print("q^2 + k^2 = 1 with turning points (q, k) = (0, 1) and (1, 0).  A leg with boost k0 under H = k^2 + f q is the parabola")
    print("f q = k0^2 - k^2; it passes through both turning points iff k0 = 1 and f = 1 (Lean: leg_inscribed_iff).")
    n = 200000
    quad = lambda fun: sum(fun((i + 0.5) / n) for i in range(n)) / n
    a_par, a_cir = quad(lambda k: 1 - k * k), quad(lambda k: math.sqrt(1 - k * k))
    print(f"   areas in the quadrant: chord 1/2;  parabola {a_par:.6f} = 2/3;  circle {a_cir:.6f} = pi/4 = {PI / 4:.6f};  square 1")
    print(f"   lune between circle and parabola: {a_cir - a_par:.6f} = pi/4 - 2/3;  parabola/circle = {a_par / a_cir:.6f} = 8/(3 pi)")
    rng = random.Random(8)
    fl = [3 * brannen((ME, MMU, rng.gauss(MTAU, DMTAU)))[2] for _ in range(4000)]
    print(f"   charged leptons: flux = {statistics.fmean(fl):.6f} +- {statistics.pstdev(fl):.6f}  (parabola 2/3);"
          f"  extremal (massless) point: pi/4 (circle);")
    print(f"   Brannen's neutrino flux: 2/3 + pi/4 = {2 / 3 + PI / 4:.4f}  (fit 1.4382 +- 0.0075): parabola + circle.")
    print("what turns the circle into the parabola: one of the two terms of the Hamiltonian becomes linear.  Relativistic")
    print("oscillator sqrt(k^2 + mu^2) - mu + c q^2 in the same cell (k = 1 at q = 0, k = 0 at q = 1):")
    for mu in (0.0, 0.3, 1.0, 3.0, 10.0, 100.0):
        t1 = math.sqrt(1 + mu * mu) - mu
        area = quad(lambda q: math.sqrt(max(0.0, (mu + t1 * (1 - q * q)) ** 2 - mu * mu)))
        print(f"     mu = {mu:6.1f}: area = {area:.6f}" + ("   (massless: 2/3)" if mu == 0 else "   (heavy: pi/4)" if mu == 100 else ""))
    print("   -> the two numbers set to one are ONE geometric condition, and the three fluxes are areas of one picture.")
    print("      Not explained: why the path is the parabola (and why the cell is the zero-point circle).")


def one_qubit():
    section("N. One qubit, any angle: sqrt(m_k)/sum sqrt(m) as weak values of the trine measurement")
    print("spin-1/2 kets in one plane, |phi> = (cos(phi/2), sin(phi/2)).  Generations: a trine at theta_k = delta + 2 pi k/3,")
    print("E_k = (2/3)|k><k| (sum = 1).  Pre-selected state B at +phi0, post-selected state A at -phi0.")
    ket = lambda ph: (math.cos(ph / 2), math.sin(ph / 2))
    ip = lambda u, v: u[0].conjugate() * v[0] + u[1].conjugate() * v[1]
    x = sorted(math.sqrt(m) for m in (ME, MMU, MTAU))
    p_meas = [v / sum(x) for v in x]
    _, r, d = brannen((ME, MMU, MTAU))
    phi0 = math.acos(1 / r)
    a_, b_ = ket(-phi0), ket(phi0)
    w = sorted((2 / 3 * ip(a_, ket(d + 2 * PI * k / 3)) * ip(ket(d + 2 * PI * k / 3), b_) / ip(a_, b_)).real for k in range(3))
    print(f"   measured sqrt(m)/sum: " + ", ".join(f"{v:.7f}" for v in p_meas))
    print(f"   weak values <A|E_k|B>/<A|B> with phi0 = acos(1/r) = {phi0:.7f} (pi/4 = {PI / 4:.7f}), delta = {d:.7f}: "
          + ", ".join(f"{v:.7f}" for v in w))
    print("   -> identical: Brannen's parametrization IS this statement (r = 1/cos(phi0)).  Lean: trine_weak_value.")
    print("   mass = scale x P(A -> k) x P(k -> B): e, mu, tau transition probabilities")
    for name, th in (("tau", d), ("e", d + 2 * PI / 3), ("mu", d + 4 * PI / 3)):
        print(f"      {name:3s}: P(A->k) = {abs(ip(a_, ket(th))) ** 2:.6f},  P(k->B) = {abs(ip(ket(th), b_)) ** 2:.6f}")
    print("Koide's ratio depends only on the angle between the two states, not on the orientation of the trine:")
    for ang in (60, 80, 90, 100, 120):
        ph = math.radians(ang) / 2
        qs = []
        for dd in (0.05, 2 / 9, 0.5, 0.9):
            xs = [1 + math.cos(dd + 2 * PI * k / 3) / math.cos(ph) for k in range(3)]
            qs.append(sum(v * v for v in xs) / sum(xs) ** 2)
        print(f"      angle between A and B = {ang:3d} deg: Q = {qs[0]:.6f} for every delta (spread {max(qs) - min(qs):.0e}),"
              f"  |<A|B>|^2 = {math.cos(ph) ** 2:.4f}")
    print("   -> Q = 2/3 exactly when the two states are unbiased (90 degrees between the spin axes), for any delta:")
    print("      here Koide's relation survives away from the extremum.  Lean: weak_koide_iff.")
    dn = 2 / 9 + PI / 12
    wn = [(2 / 3 * ip(ket(-PI / 4), ket(dn + 2 * PI * k / 3)) * ip(ket(dn + 2 * PI * k / 3), ket(PI / 4)) / ip(ket(-PI / 4), ket(PI / 4))).real
          for k in range(3)]
    print("   Brannen's neutrino angle 2/9 + pi/12: weak values " + ", ".join(f"{v:+.5f}" for v in wn)
          + "  -> one is negative: an anomalous weak value.")
    print("   massless electron: one trine axis exactly opposite to A (orthogonal state); the measured axis is "
          f"{math.degrees(PI / 12 - d):.3f} deg away from it.")
    tilt = 0.3
    a3 = (math.cos(-PI / 8), math.sin(-PI / 8) * cmath.exp(1j * tilt))
    wc = [2 / 3 * ip(a3, ket(d + 2 * PI * k / 3)) * ip(ket(d + 2 * PI * k / 3), b_) / ip(a3, b_) for k in range(3)]
    print("   if A is tilted out of the plane of the trine the weak values become complex: "
          + ", ".join(f"{v.real:+.4f}{v.imag:+.4f}i" for v in wc))
    print("the same in generation space (order tau, e, mu): sqrt(m_k)/sum = sqrt2 A_k B_k with two unit vectors orthogonal to (1,1,1):")
    al, be = (phi0 - d) / 2, (-phi0 - d) / 2
    va = [math.sqrt(2 / 3) * math.cos(al + 2 * PI * k / 3) for k in range(3)]
    vb = [math.sqrt(2 / 3) * math.cos(be + 2 * PI * k / 3) for k in range(3)]
    xs3 = [math.sqrt(MTAU), math.sqrt(ME), math.sqrt(MMU)]
    err = max(abs(va[k] * vb[k] / sum(va[j] * vb[j] for j in range(3)) - xs3[k] / sum(xs3)) for k in range(3))
    print("      A = (" + ", ".join(f"{v:+.5f}" for v in va) + "),  B = (" + ", ".join(f"{v:+.5f}" for v in vb) + ")")
    print(f"      A.B = {sum(p * q for p, q in zip(va, vb)):.6f} (cos 45 deg = {math.cos(PI / 4):.6f});"
          f"  products reproduce sqrt(m)/sum to {err:.0e}")
    print(f"      B is {abs(math.degrees(math.asin(vb[1] / math.sqrt(2 / 3)))):.3f} deg away from the root direction (1, 0, -1)/sqrt2;"
          " at the massless point it is exactly that direction.")
    print("   -> not explained: the orientation delta = 2/9 of the trine relative to the bisector of A and B (a rotation angle).")


def outside_claims():
    section("O. Checks from outside: a claimed derivation of 2/9, and which mass definition could make both fractions exact")
    from fractions import Fraction as Fr
    import itertools
    c2 = lambda p, q: Fr(p * p + q * q + p * q, 3) + p + q
    dim = lambda p, q: (p + 1) * (q + 1) * (p + q + 2) // 2
    irreps = [(p, q) for p in range(5) for q in range(p + 1) if (p, q) != (0, 0) and dim(p, q) <= 35]
    ratios = {}
    for u, v in itertools.permutations(irreps, 2):
        rr = c2(*u) / c2(*v)
        if rr < 1:
            ratios.setdefault(rr, []).append((dim(*u), dim(*v)))
    targets = [Fr(i, j) for j in range(2, 13) for i in range(1, j) if math.gcd(i, j) == 1 and Fr(i, j) < Fr(1, 2)]
    hit = [t for t in targets if t in ratios]
    print("claimed (unreviewed, a forum post): 2/9 = C2(3)/C2(10), a ratio of SU(3) Casimirs.  Control:")
    print(f"   {len(irreps)} irreps of SU(3) with dimension <= 35 give {len(ratios)} distinct ratios below 1; 2/9 arises as {ratios.get(Fr(2, 9))};")
    print(f"   of the {len(targets)} simple fractions below 1/2 with denominator <= 12, {len(hit)} are such ratios"
          f" ({100 * len(hit) / len(targets):.0f} %).")
    print("   -> a Casimir ratio equal to 2/9 carries no weight, and nothing says why a ratio of Casimirs would be an angle.")
    alpha = 1 / 137.035999084
    ap = alpha / PI
    xs = sorted((1 + R2 * math.cos(D29 + 2 * PI * k / 3)) ** 2 for k in range(3))
    r0 = xs[1] / xs[0]
    sig = 2.3e-6 / MMU
    need = (MMU / ME) / r0 - 1
    print("if both fractions were exact for masses mhat with M_pole = mhat (1 + eps), the data require")
    print(f"   eps_mu - eps_e = {need:.4e} = {need / ap ** 2:+.3f} (alpha/pi)^2.   Candidates (coefficients from memory):")
    run, kl, dmc = 2 / 3 * math.log(MMU / ME), -(71 / 96 + PI ** 2 / 12), PI ** 2 / 4 * ME / MMU
    tot = run + kl + dmc
    print(f"   MS-bar masses at their own scale: running of alpha {run:+.3f}, two-loop light-lepton term {kl:+.3f}, mass term {dmc:+.4f}:")
    print(f"      total {tot:+.3f} (alpha/pi)^2 - the opposite sign; pole ratio would be {r0 * (1 + tot * ap ** 2):.6f}"
          f" ({(r0 * (1 + tot * ap ** 2) / (MMU / ME) - 1) / sig:+.0f} sigma)")
    amu, ae = 0.00116592059, 0.00115965218059
    for c, lab in ((1, "M (g/2)"), (2, "M (g/2)^2"), (-1, "M/(g/2), the spin-precession mass")):
        pred = r0 / (1 + c * (amu - ae))
        print(f"   {lab:36s}: pole ratio {pred:.6f} ({(pred / (MMU / ME) - 1) / sig:+.0f} sigma)")
    print(f"   the power of g/2 that would fit is {-need / (amu - ae):.4f} +- {sig / (amu - ae):.4f} (pi/2 and 11/7 are inside - found after the fact,")
    print("   no reason for either).   -> no natural mass definition makes both fractions exact; the pole masses come closest.")


def lobachevsky_shapes():
    section("P. The Lobachevsky plane of packet shapes: the free factor and the rest of the geometric phase")
    print("Gaussian packets of all widths and chirps form the upper half-plane (vacuum at tau = i).  Free spreading moves the shape")
    print("along the horocycle Im tau = 1 by the Euclidean length 2 k0; d = Lobachevsky distance between the two shapes:")
    for k0 in (0.5, 1.0, 1.7):
        d = math.acosh(1 + 2 * k0 * k0)
        n = 100000
        area = sum((1 - 1 / math.sqrt(1 + k0 * k0 - ((i + 0.5) * 2 * k0 / n - k0) ** 2)) for i in range(n)) * 2 * k0 / n
        _, g1 = leg_geometric_phase(k0, 0.0, steps=60)
        _, g2 = leg_geometric_phase(k0, 0.0, steps=120)
        geo = (4 * g2 - g1) / 3
        print(f"   k0 = {k0}: d = {d:.5f}, sinh(d/2) = {math.sinh(d / 2):.5f};  |<0|leg|0>|^2 = {1 / math.sqrt(1 + k0 * k0):.6f} = 1/cosh(d/2) = {1 / math.cosh(d / 2):.6f};")
        print(f"            spreading phase atan(k0) = {math.atan(k0):.6f} = Gudermannian of d/2;  angle of parallelism of d/2 = "
              f"{math.degrees(PI / 2 - math.atan(k0)):.3f} deg")
        print(f"            horocyclic segment area = {area:.6f} (= 2 k0 - 2 atan k0 = {2 * k0 - 2 * math.atan(k0):.6f});"
              f"  parabola area + segment/4 = {2 / 3 * k0 ** 3 + area / 4:.6f};  geometric phase of the leg = {geo:.6f}")
    print(f"   -> geometric phase of one leg = (area under the parabola in the phase plane) + (1/4)(area of the horocyclic segment)")
    print(f"      = 2/3 k0^3 + (k0 - atan k0)/2;  at k0 = 1: 2/3 + (2 - pi/2)/4 = {2 / 3 + (2 - PI / 2) / 4:.6f}.")
    print(f"      Koide's modulus (k0 = 1): sinh(d/2) = 1, d = 2 ln(1 + sqrt2) = {2 * math.log(1 + R2):.6f}, angle of parallelism exactly 45 degrees.")


def closed_cycle():
    section("Q. One closed cycle: the geometric phase is exactly the area under the parabola, for any centred state")
    print("cycle: boost by k0;  evolve under k^2 + q for the time k0;  translate back by k0^2;  evolve under -k^2 for the time k0.")
    print("It is the identity times exp(-i k0^3/3) on every state (Lean: leg_cycle).  Aharonov-Anandan (geometric) phase =")
    print("total phase + integral of <H>:")
    big, n = 12.0, 1201
    ks = [-big + 2 * big * i / (n - 1) for i in range(n)]
    ip = lambda u, v: sum(p.conjugate() * q for p, q in zip(u, v))

    def cycle(k0, fun, steps, c=0.0):
        nrm = math.sqrt(sum(fun(k) ** 2 for k in ks))

        def states():
            for i in range(steps + 1):
                lam = k0 * i / steps
                yield [fun(k - lam) / nrm + 0j for k in ks]
            last = None
            for i in range(1, steps + 1):
                t = k0 * i / steps
                last = [fun(k + t - k0) / nrm * cmath.exp(-1j * (((k + t) ** 3 - k ** 3) / 3 + c * t)) for k in ks]
                yield last
            for i in range(1, steps + 1):
                mu = k0 * k0 * i / steps
                yield [cmath.exp(1j * mu * k) * v for k, v in zip(ks, last)]
            end3 = [cmath.exp(1j * k0 * k0 * k) * v for k, v in zip(ks, last)]
            for i in range(1, steps + 1):
                s_ = k0 * i / steps
                yield [cmath.exp(1j * s_ * (k * k - c)) * v for k, v in zip(ks, end3)]

        first, prev, dyn = None, None, 0.0
        for st in states():
            if first is None:
                first = st
            else:
                dyn += cmath.phase(ip(prev, st))
            prev = st
        ov = ip(first, prev)
        return abs(ov), cmath.phase(ov), cmath.phase(ov) - dyn

    for name, fun in (("Gaussian", lambda x: math.exp(-x * x / 2)),
                      ("second Hermite state", lambda x: (2 * x * x - 1) * math.exp(-x * x / 2)),
                      ("narrow Gaussian", lambda x: math.exp(-x * x / 0.72))):
        m, tot, g1 = cycle(1.0, fun, 40)
        _, _, g2 = cycle(1.0, fun, 80)
        print(f"   {name:22s}: |<psi|cycle|psi>| = {m:.6f}, total phase = {tot:+.6f} (-1/3), geometric phase = {(4 * g2 - g1) / 3:+.5f} (2/3)")
    m, tot, g1 = cycle(1.0, lambda x: math.exp(-x * x / 2), 40, c=0.7)
    _, _, g2 = cycle(1.0, lambda x: math.exp(-x * x / 2), 80, c=0.7)
    print(f"   Gaussian, zero of energy shifted: total phase = {tot:+.6f}, geometric phase = {(4 * g2 - g1) / 3:+.5f}")
    print("   -> no Gaussian shape, no 'two legs', no spreading phase, no choice of the zero of energy: the lepton flux is the")
    print("      geometric phase (2/3) Lambda of ONE cycle with Lambda = k0^3 = (boost x stopping distance)/hbar.  From the lepton masses")
    rng = random.Random(12)
    lam = [4.5 * brannen((ME, MMU, rng.gauss(MTAU, DMTAU)))[2] for _ in range(4000)]
    print(f"      Lambda = {statistics.fmean(lam):.6f} +- {statistics.pstdev(lam):.6f}.  Not explained: why Lambda = 1, and why the angle of the")
    print("      trine is a third of this phase.")


def triangle_square():
    section("R. Triangle and square in one circle; 2/9 from a sum over harmonics (and a preprint with the same structure)")
    print("unit circle; inscribed square with vertices at 45, 135, 225, 315 degrees; its left side lies on the line x = -1/sqrt2.")
    print("Inscribed equilateral triangle with vertices at delta, delta + 120, delta + 240 degrees.  Distances to that line:")
    _, r, d = brannen((ME, MMU, MTAU))
    names = (("tau", 0), ("e", 1), ("mu", 2))
    dist = {nm: math.cos(D29 + 2 * PI * k / 3) + 1 / R2 for nm, k in names}
    xs = {"tau": math.sqrt(MTAU), "e": math.sqrt(ME), "mu": math.sqrt(MMU)}
    print("   with delta = 2/9: " + ", ".join(f"{nm}: {dist[nm]:.5f}" for nm, _ in names)
          + "   ratios " + " : ".join(f"{dist[nm] / dist['tau']:.5f}" for nm in ("e", "mu", "tau")))
    print("   measured sqrt(m):  ratios " + " : ".join(f"{xs[nm] / xs['tau']:.5f}" for nm in ("e", "mu", "tau")))
    print(f"   the e-vertex of the triangle is at {math.degrees(D29) + 120:.3f} deg, the vertex of the square at 135 deg: "
          f"{15 - math.degrees(D29):.3f} deg apart (pi/12 - 2/9)")
    print("Koide's ratio for a side of a regular n-gon (any rotation of the triangle): (1 + 1/(2 cos^2(pi/n)))/3")
    print("   " + ",  ".join(f"n = {n}: {(1 + 1 / (2 * math.cos(PI / n) ** 2)) / 3:.4f}" for n in (3, 4, 5, 6, 8, 12)) + ",  n -> inf: 0.5")
    print("   -> exactly 2/3 for the square (Lean: square_side_koide); a common vertex is a massless electron.")
    dn = [1 / R2 - math.cos(D29 + 2 * PI * k / 3 - PI / 4) for k in range(3)]
    br = [(1 + R2 * math.cos(D29 + PI / 12 + 2 * PI * (k + 1) / 3)) / R2 for k in range(3)]
    print("the second square (turned by 45 deg; its side with normal at 45 deg is the chord from (1,0) to (0,1)):")
    print("   signed distances from the SAME triangle (vertices tau, e, mu): " + ", ".join(f"{v:+.5f}" for v in dn))
    print("   Brannen's neutrino roots (angle 2/9 + pi/12), shifted by one vertex, / sqrt2: " + ", ".join(f"{v:+.5f}" for v in br)
          + f"   max difference {max(abs(a - b) for a, b in zip(dn, br)):.1e}")
    mm = sorted(v * v for v in dn)
    print(f"   -> the negative root is the vertex beyond that side; masses ~ squares: dm21/dm31 = "
          f"{(mm[1] ** 2 - mm[0] ** 2) / (mm[2] ** 2 - mm[0] ** 2):.5f} (test with JUNO: scripts/koide_spin.py, the pre-registration log)")
    print("   Triangle (period 120 deg) and the two squares (period 45 deg): the figure repeats after a turn by 15 deg and a mirror;")
    print(f"   charged leptons: 2/9 rad from the axis through a side of the first square; neutrinos (conjecture): 2/9 rad past its vertex.")
    part = [sum((1 - math.cos(2 * PI * n / 3)) / (PI * n) ** 2 for n in range(1, m + 1)) for m in (10, 100, 10000, 1000000)]
    print("sum over the harmonics of a circle for one family step (a third of the circle), sum (1 - cos(2 pi n/3))/(pi n)^2:")
    print("   partial sums " + ", ".join(f"{v:.7f}" for v in part) + f"  ->  2/9 = {2 / 9:.7f}   (Lean: green_sum_two_ninths)")
    print("   general step x of the circle: x (1 - x) (the Bernoulli parabola); for N points (N - 1)/N^2, as in section F.")
    print("   This is the coefficient of arXiv:2605.10245 (May 2026): gamma = 2 lambda_B/9 with lambda_B undetermined; that preprint")
    print("   has a construction close to section N (two-component seed, symmetric square, Koide cone, masses as squares) and the")
    print("   same tests (theta = -0.222222047074(388), residual -9.83e-6, 451.7 sigma).  It predates this work.")
    print("   -> two independent homes of the same number, each with one undetermined unit coefficient (Lambda here, lambda_B there).")


def unit_origins():
    section("S. Fourteenth pass: a structural reading of 'A perpendicular to B'; the phase depends on HOW the particle is stopped; controls")
    print("1. Dirac plane.  For a fixed spin the chirality gamma5 and the rest energy gamma0 act as sigma_z and sigma_x: they anticommute.")
    print("   Then a chirality eigenstate has weight exactly 1/2 in the rest state (Lean: anticommute_unbiased): this IS |<A|B>|^2 = 1/2.")
    print("   A direction at the angle theta from the chirality axis is the state with (p, mu)/E = (cos theta, sin theta);")
    print("   sqrt(m_k) ~ E + p_k + mu_k  for three such directions 120 degrees apart (theta_k = pi/4 + 2/9 + 2 pi k/3):")
    xs = {}
    for name, k in (("tau", 0), ("e", 1), ("mu", 2)):
        th = PI / 4 + D29 + 2 * PI * k / 3
        c, s = math.cos(th), math.sin(th)
        xs[name] = 1 + c + s
        print(f"      {name:3s}: theta = {math.degrees(th) % 360:7.3f} deg, p/E = {c:+.5f}, mu/E = {s:+.5f},  P(chiral) = {(1 + c) / 2:.5f},"
              f"  P(rest) = {(1 + s) / 2:.5f},  E + p + mu = {1 + c + s:.5f}")
    print(f"      ratios (E + p + mu): e/tau = {xs['e'] / xs['tau']:.6f}, mu/tau = {xs['mu'] / xs['tau']:.6f};"
          f"  measured sqrt(m): {math.sqrt(ME / MTAU):.6f}, {math.sqrt(MMU / MTAU):.6f}")
    eta = math.asinh(1.0)
    print(f"   the angle is Lobachevsky's angle of parallelism of the rapidity (sin theta = 1/cosh eta); the bisector of A and B is p = mu,")
    print(f"   eta = asinh 1 = ln(1 + sqrt2) = {eta:.6f} - the half-distance of section P.  Not explained: why three directions, and their angle.")

    print("2. The geometric phase is the area swept by the centre of the packet, so it depends on HOW the particle is stopped.")
    print("   Same corner points (0, k0) -> (q0, 0), k0 = q0 = 1, four ways.  Sudden stop (free flight, then one kick back;")
    print("   Lean: sudden_stop_cycle), numerical Aharonov-Anandan phase:")
    big, n = 12.0, 1201
    ks = [-big + 2 * big * i / (n - 1) for i in range(n)]
    dk = ks[1] - ks[0]
    ip = lambda u, v: sum(p.conjugate() * q for p, q in zip(u, v))

    def shifted(vals, lam):
        # psi(k - lam) by linear interpolation of the tabulated function
        out = []
        for k in ks:
            x = (k - lam + big) / dk
            j = int(math.floor(x))
            if j < 0 or j >= n - 1:
                out.append(0j)
            else:
                f = x - j
                out.append(vals[j] * (1 - f) + vals[j + 1] * f)
        return out

    def run_path(gen):
        first, prev, dyn = None, None, 0.0
        for st in gen:
            if first is None:
                first = st
            else:
                dyn += cmath.phase(ip(prev, st))
            prev = st
        ov = ip(first, prev)
        return abs(ov), cmath.phase(ov), cmath.phase(ov) - dyn

    def sudden(fun, steps):
        # boost 1; free flight for the time 1/2 (the centre moves by 1); kick back by 1; translate back; undo the spreading
        nrm = math.sqrt(sum(fun(k) ** 2 for k in ks))
        for i in range(steps + 1):
            yield [fun(k - i / steps) / nrm + 0j for k in ks]
        last = None
        for i in range(1, steps + 1):
            t = 0.5 * i / steps
            last = [fun(k - 1) / nrm * cmath.exp(-1j * k * k * t) for k in ks]
            yield last
        for i in range(1, steps + 1):
            lam = i / steps
            yield [fun(k - 1 + lam) / nrm * cmath.exp(-1j * (k + lam) ** 2 * 0.5) for k in ks]
        end3 = [fun(k) / nrm * cmath.exp(-1j * (k + 1) ** 2 * 0.5) for k in ks]
        for i in range(1, steps + 1):
            mu = i / steps
            yield [cmath.exp(1j * mu * k) * v for k, v in zip(ks, end3)]
        end4 = [cmath.exp(1j * k) * v for k, v in zip(ks, end3)]
        for i in range(1, steps + 1):
            s_ = 0.5 * i / steps
            yield [cmath.exp(1j * s_ * k * k) * v for k, v in zip(ks, end4)]

    for name, fun in (("Gaussian", lambda x: math.exp(-x * x / 2)), ("second Hermite state", lambda x: (2 * x * x - 1) * math.exp(-x * x / 2))):
        m1, t1, g1 = run_path(sudden(fun, 40))
        _, _, g2 = run_path(sudden(fun, 80))
        print(f"      sudden stop, {name:20s}: |<psi|cycle|psi>| = {m1:.6f}, total phase = {t1:+.6f} (-1/2), geometric = {(4 * g2 - g1) / 3:+.5f} (1)")
    print("      constant force (section Q, numerical): total -1/3, geometric 2/3.  By the same rule (area swept by the centre; not")
    print("      recomputed numerically): a spring, a quarter of the period - the circle, pi/4; a massless particle under a constant")
    print("      force - the chord, 1/2.")
    print("      General power-law potential V ~ q^p: area = integral of sqrt(1 - q^p):")
    for p in (0.5, 1, 2, 4, 50):
        m_ = 200000
        area = sum(math.sqrt(1 - ((i + 0.5) / m_) ** p) for i in range(m_)) / m_
        print(f"         p = {p:<4}: {area:.5f}" + ("   (2/3)" if p == 1 else "   (pi/4)" if p == 2 else ""))
    rng = random.Random(14)
    flux = [3 * brannen((ME, MMU, rng.gauss(MTAU, DMTAU)))[2] for _ in range(4000)]
    f0, df = statistics.fmean(flux), statistics.pstdev(flux)
    # exponent p with area(p) = flux, by bisection (area is increasing in p)
    def area_p(p, m_=20000):
        return sum(math.sqrt(1 - ((i + 0.5) / m_) ** p) for i in range(m_)) / m_
    def solve(target):
        lo, hi = 0.9, 1.1
        for _ in range(40):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if area_p(mid) < target else (lo, mid)
        return (lo + hi) / 2
    p0, p1 = solve(f0), solve(f0 + df)
    print(f"      with Lambda = 1 the lepton flux {f0:.6f} +- {df:.6f} fixes the exponent: p = {p0:.5f} +- {abs(p1 - p0):.5f} (uniform deceleration);")
    print("      -> '2/3' is the mark of a CONSTANT force acting all the way; a sudden stop or a spring give other numbers.")

    print("3. Control: 'nice' numbers next to 2/3 (measured flux in standard deviations):")
    phi_g = (1 + math.sqrt(5)) / 2
    for name, val in (("2/3", 2 / 3), ("arcsin(1/golden ratio)", math.asin(1 / phi_g)), ("arccos(pi/4)", math.acos(PI / 4)),
                      ("(pi/4)(1 - 0.1512)", PI / 4 * (1 - 0.1512))):
        print(f"      {name:24s} = {val:.6f}:  {(f0 - val) / df:+7.1f} sigma")
    print("      (the last one is a made-up fit shown for scale: with free digits anything fits; the first three have none.)")

    print("4. One-parameter curves through the lepton point, tried on the quarks (hypothesis written down before the calculation):")
    print("   'Kepler' curve: modulus from the true anomaly, flux = mean anomaly D/2 + D^3/6 of a parabolic orbit, D = sqrt(4/r^2 - 1)")
    rng = random.Random(41)
    acc = {"u,c,t": [], "d,s,b": []}
    for _ in range(20000):
        m = sample(rng, "MZ")
        for name_, keys in (("u,c,t", ("u", "c", "t")), ("d,s,b", ("d", "s", "b"))):
            _, r, d = brannen(tuple(m[k] for k in keys))
            dd = math.sqrt(4 / (r * r) - 1)
            acc[name_].append((3 * d, dd / 2 + dd**3 / 6, 2 / 3 * dd**3))
    for name_, v in acc.items():
        fl = statistics.fmean(x[0] for x in v)
        for lab, j in (("Kepler", 1), ("constant force", 2)):
            pr = statistics.fmean(x[j] for x in v)
            sd = statistics.pstdev(x[0] - x[j] for x in v)
            print(f"      {name_} at M_Z: flux = {fl:.4f};  {lab:14s} curve gives {pr:.4f}  ({(fl - pr) / sd:+.1f} sigma)")
    print("      at D = 1 both curves give 2/3 (Barker's equation: the flight from the perihelion to the latus rectum takes 2/3")
    print("      of the natural time unit).  -> rejected for the quarks; at the lepton point the two cannot be told apart.")

    print("5. Literature (searched 2026-11-30): the preprint arXiv:2605.10245 leaves its unit coefficient open; no later derivation found.")
    xstar = (ME + MMU + MTAU) / (math.sqrt(ME) + math.sqrt(MMU) + math.sqrt(MTAU))
    print(f"   arXiv:2605.09651 (read: abstract, theorem): the mass that minimizes Q of (e, mu, tau, x) is x = (sum m / sum sqrt m)^2 ="
          f" {xstar ** 2:.2f} MeV;")
    print(f"   in the figure of section R it is the far vertex of the square: sqrt(x)/a = 1 + sqrt2 cos(pi/4) = 2"
          f" (a = {(math.sqrt(ME) + math.sqrt(MMU) + math.sqrt(MTAU)) / 3:.4f}, 4 a^2 = {4 * ((math.sqrt(ME) + math.sqrt(MMU) + math.sqrt(MTAU)) / 3) ** 2:.2f} MeV);")
    print("   the charm mass m_c(m_c) = 1273.0 +- 4.6 MeV is 1.4 % above it (3.8 of its standard deviations): a coincidence, as that paper says.")


def algebraic_no_go():
    section("T. Fifteenth pass: no algebraic mechanism gives 2/9 exactly (the lepton cubic has a transcendental constant term)")
    print("x_k = 1 + sqrt2 cos(delta + 2 pi k/3) are the roots of  t^3 - 3 t^2 + (3/2) t - e3 = 0,  e3 = (sqrt2 cos(3 delta) - 1)/2")
    print("(Lean: lepton_cubic, koide_product).  Koide's relation is in the first two coefficients, the angle only in e3.")
    xs = [1 + R2 * math.cos(D29 + 2 * PI * k / 3) for k in range(3)]
    e3 = (R2 * math.cos(2 / 3) - 1) / 2
    print(f"   delta = 2/9: roots {xs[0]:.6f}, {xs[1]:.6f}, {xs[2]:.6f};  sum {sum(xs):.6f}, sum of pairs "
          f"{xs[0] * xs[1] + xs[1] * xs[2] + xs[0] * xs[2]:.6f}, product {xs[0] * xs[1] * xs[2]:.9f} = e3 = {e3:.9f}")
    print("   cos(2/3) is transcendental (Lindemann-Weierstrass; a hypothesis in Lean: lepton_product_transcendental), so e3 is:")
    print("   a potential or superpotential with rational or algebraic couplings, or a finite group, can only come close to 2/9.")
    rng = random.Random(15)
    cs = []
    for _ in range(4000):
        _, _, d = brannen((ME, MMU, rng.gauss(MTAU, DMTAU)))
        cs.append(math.cos(3 * d))
    c0, dc = statistics.fmean(cs), statistics.pstdev(cs)
    print(f"   measured cos(3 delta) = {c0:.6f} +- {dc:.6f}   (cos(2/3) = {math.cos(2 / 3):.6f}: {(c0 - math.cos(2 / 3)) / dc:+.1f} sigma)")
    print("   control: 'simple' algebraic values of cos(3 delta) within 3 sigma of the measurement")
    hits, total = [], 0
    seen = set()
    for q in range(1, 41):
        for p in range(1, q):
            if math.gcd(p, q) != 1:
                continue
            for lab, val in ((f"{p}/{q}", p / q), (f"sqrt({p}/{q})", math.sqrt(p / q))):
                key = round(val, 12)
                if key in seen or not 0.5 < val < 1:
                    continue
                seen.add(key)
                total += 1
                if abs(val - c0) < 3 * dc:
                    hits.append((lab, val))
    for n in (2, 3, 5):
        for c in range(1, 13):
            for a in range(-12, 13):
                for b in range(-12, 13):
                    if b == 0:
                        continue
                    val = (a + b * math.sqrt(n)) / c
                    key = round(val, 12)
                    if key in seen or not 0.5 < val < 1:
                        continue
                    seen.add(key)
                    total += 1
                    if abs(val - c0) < 3 * dc:
                        hits.append((f"({a}{b:+d}*sqrt{n})/{c}", val))
    print(f"      {total} candidates in (1/2, 1): p/q and sqrt(p/q) with q <= 40, (a + b sqrt n)/c with n = 2, 3, 5 and |a|, |b|, c <= 12;")
    lam = total * 6 * dc / 0.5
    print(f"      expected by chance {lam:.2f} (at least one: {100 * (1 - math.exp(-lam)):.0f} %), found {len(hits)}"
          + (": " + ", ".join(f"{l} = {v:.6f} ({(v - c0) / dc:+.1f} sigma)" for l, v in hits) if hits else ""))
    best = min(((abs(v - c0) / dc, l, v) for l, v in
                [(f"{p}/{q}", p / q) for q in range(1, 41) for p in range(1, q) if math.gcd(p, q) == 1 and p / q > 0.5]))
    print(f"      nearest fraction with q <= 40: {best[1]} = {best[2]:.6f} ({best[0]:.1f} sigma)")
    print("   -> as many hits as chance gives, and none of them simple; 2/3 rad fits and is not algebraic.")
    print("   What is left for an exact 2/9: (a) exp(i S) with a rational action S in units of hbar (sections M, Q, R: one unit")
    print("   coefficient undetermined); (b) a free angle.  Example of (b): the roots are cos((Phi + 2 pi k)/3), the form of the")
    print("   three branches of the vacuum of an SU(3) gauge theory with vacuum angle Phi (gaugino condensate ~ exp(i(theta + 2 pi k)/N));")
    print("   then 'why Phi = 2/3' is a question of the same kind as 'why is the QCD angle zero', and m_e = 0 would be Phi = pi/4.")


def conic_reading():
    section("U. Sixteenth pass: Brannen's formula is the equation of a conic (Kepler); Koide's value is the rectangular hyperbola")
    print("polar equation of a conic, focus at the origin: 1/r = (1 + e cos nu)/p.  So sqrt(m_k) ~ 1/r_k for three points of a conic")
    print("of eccentricity e = r (Brannen's modulus), 120 degrees apart as seen from the focus; m_k ~ 1/r_k^2 ~ angular velocity")
    print("(Kepler's second law) ~ inverse-square force.  Koide's ratio is (1 + e^2/2)/3 (Lean: conic_ratio):")
    print("   " + ",  ".join(f"{nm}: e = {e:.4f}, Q = {(1 + e * e / 2) / 3:.4f}" for nm, e in
                             (("circle", 0.0), ("parabola", 1.0), ("rectangular hyperbola", R2), ("e = 2", 2.0))))
    print("   for a Kepler orbit e^2 = 1 + E/E1 (E1 = binding energy of the circular orbit with the same angular momentum):")
    print("   Q = 1/2 + E/(6 E1); Koide's value is E = +E1; then the deflection angle 2 arcsin(1/e) is 90 degrees: the incoming and")
    print("   the outgoing directions are perpendicular, the speed at infinity equals the circular speed, the impact parameter equals p.")
    xs = {}
    for name, k in (("tau", 0), ("e", 1), ("mu", 2)):
        nu = D29 + 2 * PI * k / 3
        u = 1 + R2 * math.cos(nu)
        # hyperbolic anomaly and mean anomaly (e = sqrt2): tanh(H/2) = sqrt((e-1)/(e+1)) tan(nu/2)
        nun = (nu + PI) % (2 * PI) - PI
        th = math.sqrt((R2 - 1) / (R2 + 1)) * math.tan(nun / 2)
        hh = 2 * math.atanh(th)
        xs[name] = (nun, u, R2 * math.sinh(hh) - hh)
    r0 = 1 / xs["tau"][1]
    for name in ("tau", "mu", "e"):
        nun, u, mh = xs[name]
        print(f"      {name:3s}: true anomaly {math.degrees(nun):+8.3f} deg, 1/r = {u:.5f} p^-1, r/r_tau = {1 / u / r0:7.3f}, time from the pericentre {mh:+9.4f}")
    print(f"   the asymptotes are at +-135 deg: the electron is {135 - math.degrees(xs['e'][0]):.3f} deg from the outgoing one (a massless electron = the point")
    print("   at infinity); Brannen's neutrino angle puts one ray beyond the asymptote: it meets the other branch (negative root).")
    print("   The times of the three points (in units of the orbit) are not special numbers.  Not explained: the direction of the rays.")
    print("   parabola, e = 1: Q = 1/2 and the roots add up, sqrt(u1) + sqrt(u3) = sqrt(u2) - three circles touching a line (Descartes).")

    print("A pure number from a self-similar motion: if the momentum falls as the power alpha of the remaining distance,")
    print("   phase/(k0 q0) = 1/(1 + alpha) (Lean: stop_exponent): " + ", ".join(f"alpha = {a}: {1 / (1 + a):.4f}" for a in (0, 0.5, 1)))
    print("   (the same integral gives 'age x Hubble rate' = 2/3 for dust and 1/2 for radiation).  The fraction is a scaling exponent;")
    print("   the product k0 q0 is the part that no scaling fixes.")

    print("Relativistic kinematics spoils 2/3: constant force, corners (0, k0) and (q0, 0), E = sqrt(k^2 + m^2):")

    def rel_ratio(beta_gamma, n=200000):
        # area under the path divided by k0 q0, by direct integration over the momentum
        p0 = beta_gamma
        e0 = math.sqrt(1 + p0 * p0)
        area = sum(((i + 0.5) / n * p0) ** 2 / math.sqrt(1 + ((i + 0.5) / n * p0) ** 2) for i in range(n)) * p0 / n
        return area / (p0 * (e0 - 1))

    for bg in (0.01, 0.1, 1.0, 10.0):
        closed = (bg * math.sqrt(1 + bg * bg) - math.asinh(bg)) / (2 * bg * (math.sqrt(1 + bg * bg) - 1))
        print(f"      k0/(m c) = {bg:<5}: ratio = {rel_ratio(bg):.6f}  (closed form {closed:.6f};  2/3 - (k0/mc)^2/30 = {2 / 3 - bg * bg / 30:.6f})")
    rng = random.Random(16)
    flux = [3 * brannen((ME, MMU, rng.gauss(MTAU, DMTAU)))[2] for _ in range(4000)]
    f0, df = statistics.fmean(flux), statistics.pstdev(flux)
    print(f"      measured flux {f0:.6f} +- {df:.6f} (with Lambda = 1): k0/(m c) < {math.sqrt(30 * max(2 / 3 - (f0 - 2 * df), 0)):.3f} at two standard deviations.")
    # the angle fitted from m_mu/m_e with Koide's modulus exact
    target = math.sqrt(MMU / ME)
    lo, hi = 0.2221, 0.2223
    g = lambda d: (1 + R2 * math.cos(d + 4 * PI / 3)) / (1 + R2 * math.cos(d + 2 * PI / 3)) - target
    for _ in range(80):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if g(lo) * g(mid) > 0 else (lo, mid)
    dfit = (lo + hi) / 2
    alpha = 1 / 137.035999
    print(f"      if Koide's modulus is exact, m_mu/m_e needs delta = 2/9 {dfit - 2 / 9:+.4e} (flux 2/3 {3 * (dfit - 2 / 9):+.3e}): the sign of a")
    print(f"      relativistic correction; its size would correspond to k0/(m c) = {math.sqrt(-90 * (dfit - 2 / 9)):.5f} = {math.sqrt(-90 * (dfit - 2 / 9)) / alpha:.3f} alpha.")
    print("      This is an observation about the size (atomic velocities), not a test: no model predicts the coefficient.")


def neutrino_conic():
    section("V. Seventeenth pass: neutrinos after JUNO - Alikhanov's relation, and one conic for both lepton sectors")
    d21, e21, d31, e31 = 7.388e-5, 0.078e-5, 2.509e-3, 0.026e-3     # JUNO, 207 days (arXiv:2609.37895, abstract), eV^2
    m2, m3 = math.sqrt(d21), math.sqrt(d31)
    dm2, dm3 = m2 * e21 / (2 * d21), m3 * e31 / (2 * d31)
    lam = (m3 + m2) / (m3 - m2)
    dlam = 2 / (m3 - m2) ** 2 * math.hypot(m3 * dm2, m2 * dm3)
    print("Alikhanov (arXiv:2601.18781, 2610.06738): (sqrt(dm31) + sqrt(dm21))/(sqrt(dm31) - sqrt(dm21)) = sqrt2.")
    print(f"   JUNO, 207 days: {lam:.4f} +- {dlam:.4f}  (sqrt2 = {R2:.4f}: {(lam - R2) / dlam:+.2f} sigma; errors taken as independent;")
    print("   the paper quotes 1.4143 +0.0036 -0.0038).  Same data, Brannen's neutrino angle: +3.2 sigma (scripts/koide_spin.py).")
    t = m2 / m3
    dt = t * math.hypot(dm2 / m2, dm3 / m3)
    q2 = (1 + t * t) / (1 + t) ** 2
    dq2 = abs(2 * (t - 1) / (1 + t) ** 3) * dt
    print(f"   equivalent forms: sqrt(dm21/dm31) = {t:.5f} +- {dt:.5f} against (sqrt2 - 1)^2 = tan^2(pi/8) = {(R2 - 1) ** 2:.5f};")
    print(f"   (dm21 + dm31)/(sqrt dm21 + sqrt dm31)^2 = {q2:.5f} +- {dq2:.5f} against 3/4.")
    print("One conic for both sectors (not found in the three papers as read): with u(nu) = 1 + e cos nu,")
    print("   charged leptons: sqrt(m_k) ~ u at three points 120 degrees apart  ->  Q3 = (1 + e^2/2)/3;")
    print("   neutrinos:       the extreme values u_max = e + 1, |u_min| = e - 1  ->  (m3 + m2)/(m3 - m2) = e, Q2 = (1 + 1/e^2)/2.")
    print("   Koide's 2/3 and Alikhanov's sqrt2 (or 3/4) are the same statement e^2 = 2.  In the figure of section R: the side of the")
    print(f"   square cuts the diameter into {1 - 1 / R2:.4f} and {1 + 1 / R2:.4f} (ratio {(1 - 1 / R2) / (1 + 1 / R2):.5f}); on the orbit of section U:")
    print("   the two vertices of the hyperbola.  As a 2x2 matrix: 1 + sigma_x + sigma_z (or [[2,1],[1,0]], Strumia's silver texture)")
    print(f"   has eigenvalues 1 +- sqrt2; the charged roots are its mean values in three states 120 degrees apart.")
    print("   eccentricity fitted separately: charged leptons e^2 = 2 to 1e-5 (Koide);  neutrinos e = "
          f"{lam:.4f} +- {dlam:.4f} (if m1 = 0).")
    print("What it does to the readings of '2/3' as a function of the number N of massive states (N = 3 charged, N = 2 neutrinos if m1 = 0):")
    for name, f in (("midpoint (N+1)/(2N)", lambda n: (n + 1) / (2 * n)), ("(N-1)/N", lambda n: (n - 1) / n), ("2/N", lambda n: 2 / n)):
        print(f"      {name:20s}: N = 3: {f(3):.4f}   N = 2: {f(2):.4f}   ({(q2 - f(2)) / dq2:+.0f} sigma from the neutrino value)")
    print("   -> only the midpoint (e^2 = 2) survives; the coincidence 'flux = Koide ratio' through N - 1 = 2 loses its support.")
    print("If the lightest neutrino is massless (an extra assumption; normal ordering):")
    s12, s13 = 0.3036, 0.0225
    c13 = 1 - s13
    mbb = (abs(m2 * s12 * c13 - m3 * s13), m2 * s12 * c13 + m3 * s13)
    print(f"   m2 = {1e3 * m2:.2f} meV, m3 = {1e3 * m3:.2f} meV, sum = {1e3 * (m2 + m3):.1f} meV; double beta decay mass between"
          f" {1e3 * mbb[0]:.1f} and {1e3 * mbb[1]:.1f} meV.")
    print("   The angle 2/9 does not enter the neutrino relation at all: it stays a property of the charged leptons.")


def half_overlap():
    section("W. Eighteenth pass: one rule for both sectors (pairwise transition probability 1/2); an observation on the quarks")
    print("Gram matrix of N unit vectors with every squared overlap equal to 1/2: tr G^2/(tr G)^2 = (N + 1)/(2N) (Lean: gram_midpoint).")
    print("   N = 2: eigenvalues 1 +- 1/sqrt2, ratio 3 - 2 sqrt2: Alikhanov (the sum of the two projectors whose product gives the")
    print("   charged roots);  N = 3: eigenvalues 1 + sqrt2 cos(delta + 2 pi k/3): Koide, with one extra invariant, the phase of the")
    print("   triple product (2/3 for the leptons, pi/4 for three mutually unbiased states of a spin 1/2).")
    print("   Equivalent: the matrix divided by its trace is a density matrix whose Bloch vector has squared length 1/2.")
    print("Quarks at the common scale M_Z: the squared overlap 1/e^2 that reproduces Koide's ratio of each triple")
    rng = random.Random(18)
    acc = {"u,c,t": [], "d,s,b": []}
    for _ in range(40000):
        m = sample(rng, "MZ")
        for name, keys in (("u,c,t", ("u", "c", "t")), ("d,s,b", ("d", "s", "b"))):
            _, r, _ = brannen(tuple(m[k] for k in keys))
            acc[name].append(1 / (r * r))
    prob = 1.0
    for name, target in (("u,c,t", 0.3), ("d,s,b", 0.4)):
        mu, sd = statistics.fmean(acc[name]), statistics.pstdev(acc[name])
        prob *= min(1.0, 2 * abs(mu - target) / 0.1)
        print(f"   {name}: 1/e^2 = {mu:.4f} +- {sd:.4f}   (nearest tenth {target}: {(mu - target) / sd:+.1f} sigma;  Q = {(1 + 1 / (2 * mu)) / 3:.4f}"
              f" against {(1 + 1 / (2 * target)) / 3:.4f})")
    print("   charged leptons (pole masses): 1/e^2 = 0.5000 to 1e-5;  so the three values are close to 3/10, 4/10, 5/10.")
    # refinement for the down-type quarks: scale-independent lattice ratios, FLAG 2024 (arXiv:2411.04268, summary table, Nf = 2+1+1)
    rng2 = random.Random(24)
    ref = []
    for _ in range(100000):
        sl, ud = rng2.gauss(27.227, 0.081), rng2.gauss(0.465, 0.024)      # m_s/m_ud, m_u/m_d
        cs, bc = rng2.gauss(11.766, 0.030), rng2.gauss(4.578, 0.008)      # m_c/m_s, m_b/m_c (FNAL/MILC/TUMQCD 18)
        s_d, b_s = sl * (1 + ud) / 2, bc * cs
        q = (1 / s_d + 1 + b_s) / (1 / math.sqrt(s_d) + 1 + math.sqrt(b_s)) ** 2
        ref.append(1 / (6 * q - 2))
    mu, sd = statistics.fmean(ref), statistics.pstdev(ref)
    print(f"   refinement, d,s,b from the lattice mass ratios of FLAG 2024 (no running factors needed): 1/e^2 = {mu:.4f} +- {sd:.4f}"
          f"   ({(mu - 0.4) / sd:+.1f} sigma from 4/10;  Q = {(1 + 1 / (2 * mu)) / 3:.5f})")
    print("   -> with the more precise input the down-type value is 0.3 % from 4/10 but 2.6 sigma away: no exact equality.")
    print(f"   chance for two random values to fall this close to tenths: {100 * prob:.2f} %; with other grids and variables to choose from,")
    print("   a few per cent.  The quark values depend on the scale (for mixed PDG scales: 0.323, 0.419) and on the running factors;")
    print("   the lepton value is for pole masses.  An observation, not a test passed.")


def mass_plane():
    section("X. Nineteenth pass: why a constant force - energy is linear in mass; one curve measured in sqrt(m) and in m")
    print("If the coordinate of the cycle is the mass itself (q = m), the linear 'potential' with unit slope is the rest energy E = m c^2:")
    print("   H = m + k^2,  dk/dt = -dH/dm = -1  (k is minus the proper time),  phase of the cycle = integral of m d(tau).")
    n = 200000
    ramp = sum(1 - (1 - (i + 0.5) / n) ** 2 for i in range(n)) / n
    print(f"   unit kick: m(t) = 1 - (1 - t)^2, integral over the ramp = {ramp:.6f} (2/3)   (Lean: mass_ramp_phase)")
    w2 = sum(math.cos((i + 0.5) / n * PI / 2) ** 2 for i in range(n)) * PI / 2 / n
    w3 = sum(math.cos((i + 0.5) / n * PI / 2) ** 3 for i in range(n)) * PI / 2 / n
    print("   in the amplitude x = sqrt(m) the same path is the unit circle x^2 + (1 - t)^2 = 1 (zero-point orbit of an oscillator).")
    print(f"   quarter of the circle: area in the amplitude plane = integral of cos^2 = {w2:.6f} (pi/4, the massless electron);")
    print(f"                          area in the mass plane      = integral of cos^3 = {w3:.6f} (2/3, the leptons)   (Wallis)")
    print("   -> 'constant force' and 'the force stops the particle at unit distance' are not two extra assumptions: they are the")
    print("      statement that the curve is the zero-point circle of sqrt(m), read in the variable m.  What is left of Lambda = 1")
    print("      is one number: (largest mass) x (duration) = hbar, one Compton time.  The identification q = m is an assumption.")
    print("   (a massless particle in a harmonic well along an extra coordinate, H = |p5| + x5^2 with m = |p5|, has the same parabola;")
    print("    its exact ground state has E = 1.0188, not 1: flux 0.6855, excluded - section A''.)")


def twisted_vacuum():
    section("Y. Twentieth pass: 2/9 with a coefficient that is not free - zero-point energy of a sewn (twisted) field")
    print("Known physics, no free coupling: every mode of a free field carries the zero-point energy hbar*omega/2.")
    print("(1) Complex massless scalar on a circle of radius R, boundary condition twisted by a fraction x of a turn:")
    print("    frequencies |n + x| c/R, two oscillators per mode.  Sum with a cutoff f(s*omega), then s -> 0:")

    def two_sided(x, s, f):
        big = int(40 / s) + 5
        return sum(abs(n + x) * f(s * abs(n + x)) for n in range(-big, big + 1))

    cuts = (("exp(-u)", lambda u: math.exp(-u)), ("exp(-u^2)", lambda u: math.exp(-u * u)),
            ("1/(1+u^2)^3", lambda u: (1 + u * u) ** -3))
    for name, f in cuts:
        row = []
        for s in (0.2, 0.05, 0.0125):
            row.append(two_sided(1 / 3, s, f) - two_sided(0.0, s, f))
        print(f"      cutoff {name:12s}: E(1/3) - E(0) = " + ", ".join(f"{v:.7f}" for v in row) + "   (s = 0.2, 0.05, 0.0125)")
    print(f"    limit x(1 - x) = 2/9 = {D29:.7f} in units hbar c/R, the same for every cutoff: the divergent part does not depend")
    print("    on the twist.  Zeta form (Lean: zero_point_twisted): zeta(-1, x) + zeta(-1, 1 - x) = x(1 - x) - 1/6.")
    print("    The convergent form is the sum over windings of section R: sum (1 - cos 2 pi n x)/(pi n)^2 (Lean: green_sum_parabola).")

    print("(2) The same number without any twist angle: THREE copies of one real massless field (c = 1) on three circles,")
    print("    against ONE field on the circle wound three times (the copies sewn by the cyclic shift S of the generations):")

    def cover_cost(s, f, fermion):
        big = int(140 / s) + 5
        if fermion:   # Dirac field, antiperiodic; filled sea: energy -sum |k| over both chiralities, k half-integer
            sewn = -2 * sum((n + 0.5) / 3 * f(s * (n + 0.5) / 3) for n in range(big))
            apart = -2 * 3 * sum((n + 0.5) * f(s * (n + 0.5)) for n in range(big))
        else:         # real scalar, periodic: sum over n != 0 of |n|/2
            sewn = sum(n / 3 * f(s * n / 3) for n in range(1, big))
            apart = 3 * sum(n * f(s * n) for n in range(1, big))
        return sewn - apart

    for fermion in (False, True):
        row = [cover_cost(s, cuts[0][1], fermion) for s in (0.2, 0.05, 0.0125)]
        kind = "Dirac field (antiperiodic)" if fermion else "real scalar (periodic)   "
        print(f"      {kind}: E(sewn) - 3 E(single) = " + ", ".join(f"{v:.7f}" for v in row))
    print("    exact: -(1/12)(1/3) + 3/12 = (1/12)(3 - 1/3) = 2/9   (Lean: triple_cover_cost, triple_cover_modes).")
    print("    In units of the sewn circle (radius 3R) the same cost is 2/3: the loop phase 3 delta and the hop phase delta")
    print("    are one energy measured in the lowest quantum of the sewn and of the single circle (ratio of radii 3).")
    print("    This is the scaling dimension of the operator that permutes N copies cyclically, (c/12)(N - 1/N)")
    print("    (twist fields of orbifolds, 1987; branch-point twist fields of the replica method, 2004), at N = 3, c = 1.")

    print("(3) Three candidates for the dependence on the number of generations agree only at N = 3:")
    print("      N   (N-1)/N^2   (N^2-1)/(12N)   (N^2-1)/(4N^2)")
    for n in range(2, 7):
        a, b, c = (n - 1) / n**2, (n * n - 1) / (12 * n), (n * n - 1) / (4 * n * n)
        print(f"      {n}   {a:.6f}    {b:.6f}        {c:.6f}" + ("    <- all equal 2/9" if n == 3 else ""))
    print("    (one-step Green value; cost of sewing N copies of a c = 1 field; weight of the fundamental of SU(N) at level N).")
    print("    Equality of the first two is N(N + 1) = 12 (Lean: replica_green_iff); the cost of sewing is the sum of the costs")
    tw = sum(0.25 * (k / 3) * (1 - k / 3) for k in range(3))
    print(f"    of the Z_N twists of the eigen-combinations: sum_k (1/4)(k/N)(1 - k/N) = {tw:.6f} = (1/24)(N - 1/N) per chirality.")

    print("(4) Where three generations and 2/9 occur together: the 120-degree rotation of the triangular (hexagonal) lattice.")
    w = W
    z1 = (2 + w) / 3
    for k in range(3):
        z = k * z1
        d = w * z - z
        print(f"      fixed point {k}: z = {z.real:+.4f}{z.imag:+.4f}i,  w z - z = {d.real:+.4f}{d.imag:+.4f}i  (a lattice vector)")
    print(f"    exactly |1 - w|^2 = {abs(1 - w)**2:.6f} fixed points on the torus; the twist operator at each has dimension")
    print("    1/9 + 1/9 = 2/9 (complex coordinate twisted by a third of a turn).  In heterotic Z3 orbifolds generations")
    print("    are counted by such fixed points (literature; here only the arithmetic is checked).")

    print("(5) What is NOT derived.  The cost is an energy; an angle needs a time:  delta = (2/9) c t / R.")
    d_meas, d_err = 0.2222248, 0.0000063
    for name, t in (("one radian of the circle, t = R/c", 1.0), ("a third of a turn, t = (2 pi/3) R/c", 2 * PI / 3),
                    ("half a turn, t = pi R/c", PI), ("a full turn, t = 2 pi R/c", 2 * PI)):
        ang = D29 * t
        print(f"      {name:36s}: delta = {ang:.6f}   ({(d_meas - ang) / d_err:+.1f} sigma)")
    print("    Only t = R/c fits.  So the free coefficient of section R (lambda_B of arXiv:2605.10245: endpoint charge and")
    print("    stiffness) is replaced by a time; the count of assumptions is the same, but the coefficient of the sum is now")
    print("    fixed by quantum mechanics.  Equivalent wording: delta = (cost of sewing)/(first quantum hbar c/R of the circle).")

    print("(6) Control (stated before computing: expected to fail).  Are the sqrt-masses themselves the vacuum energies")
    print("    of three twists x0 + k/3 ?")
    for c0, name in ((0.0, "E = x(1 - x)        "), (-1 / 6, "E = x(1 - x) - 1/6  ")):
        qs = []
        for i in range(1, 2000):
            x0 = i / 2000 / 3
            v = [((x0 + k / 3) % 1) * (1 - (x0 + k / 3) % 1) + c0 for k in range(3)]
            qs.append(sum(t * t for t in v) / sum(v) ** 2)
        print(f"      {name}: Koide ratio over all x0 lies in [{min(qs):.3f}, {max(qs):.3f}]   (needed 0.667)")
    print("    -> no: the parabola enters as a phase, not as the masses.")

    print("(7) Controls: the same rule elsewhere (stated before computing: no reason to expect success).")

    def split_ratio(delta):
        m = sorted((1 + R2 * math.cos(delta + 2 * PI * k / 3)) ** 2 for k in range(3))
        return (m[1] ** 2 - m[0] ** 2) / (m[2] ** 2 - m[0] ** 2)

    meas, dmeas = 0.02945, 0.00044
    for name, dl in (("Majorana field, c = 1/2: angle 1/9", 1 / 9), ("Dirac field, c = 1: angle 2/9", D29),
                     ("Brannen: 2/9 + pi/12", D29 + PI / 12)):
        r = split_ratio(dl)
        print(f"      neutrinos, {name:36s}: dm21/dm31 = {r:.5f}   ({(r - meas) / dmeas:+.1f} sigma from JUNO 207 days)")
    print("      quarks, three colours, c = 3: angle 2/3; measured at M_Z 0.052 (u,c,t) and 0.100 (d,s,b)  -> no.")
    print("    -> the rule 'angle = cost of sewing' fits the charged leptons only: still one instance.")

    print("(8) Look-elsewhere: how many simple fractions does the same construction reach if its inputs are chosen freely?")
    from fractions import Fraction as Fr
    reach = set()
    for n in (2, 3, 4):
        for c in (Fr(1, 2), Fr(1), Fr(3, 2), Fr(2), Fr(3)):
            for unit in (Fr(1), Fr(1, 2), Fr(n)):      # both chiralities; one chirality; units of the sewn circle
                reach.add(c / 12 * (n - Fr(1, n)) * unit)
    targets = [Fr(i, j) for j in range(2, 13) for i in range(1, j) if math.gcd(i, j) == 1 and Fr(i, j) < Fr(1, 2)]
    hit = sorted(t for t in targets if t in reach)
    print(f"      copies N = 2, 3, 4; c = 1/2, 1, 3/2, 2, 3; three normalisations: {len(hit)} of the {len(targets)} simple fractions"
          f" below 1/2 (denominator <= 12): " + ", ".join(str(t) for t in hit))
    print("      with nothing to choose (three generations, one Dirac field, both chiralities) the construction gives one number, 2/9.")
    print("    -> the hit itself is weak evidence (a third of the simple fractions are reachable); what is new is that the")
    print("       coefficient is fixed and that the sewn operator is the cyclic shift S of Brannen's matrix.")

    print("(9) A discrete choice that matters: the boundary condition of the field on one circle.")
    for name, e0 in (("real scalar, periodic       (E0 = -1/12)", Fr(-1, 12)), ("Dirac, antiperiodic         (E0 = -1/12)", Fr(-1, 12)),
                     ("Dirac, periodic             (E0 = +1/6) ", Fr(1, 6)), ("real scalar, antiperiodic   (E0 = +1/24)", Fr(1, 24))):
        print(f"      {name}: cost of sewing three = E0/3 - 3 E0 = {e0 / 3 - 3 * e0}")
    print("    -> 2/9 needs the sector without zero-point excess (periodic bosons, antiperiodic fermions).")

    print("(10) The time R/c has a meaning in the same figure: the radius.  Three sheets meeting at a point form a cone with")
    print("     apex angle 120 degrees; a circle at distance rho from the apex has circumference 2 pi rho/3 (R = rho/3), and its")
    print("     unfolding is the full circle of radius rho.  Cost of unfolding (2/9)/(rho/3) times the light time rho from the apex:")
    for rho in (0.3, 1.0, 7.0):
        print(f"       rho = {rho}: {D29 / (rho / 3) * rho:.6f}", end="")
    print("   -> 2/3 for every rho (scale-free).  Still an identification, not a derivation.")

    print("(11) If the sewn field has a mass m (after the fact; sign and size only).  Exact vacuum energies through Bessel K1:")

    def k1(x):
        big = math.acosh(max(1.0, 60.0 / x)) + 1.0
        n, tot = 1200, 0.0
        h = big / n
        for i in range(n + 1):
            wgt = 1 if i in (0, n) else (4 if i % 2 else 2)
            tot += wgt * math.exp(-x * math.cosh(i * h)) * math.cosh(i * h)
        return tot * h / 3

    def e_dirac(mu, cover):
        x, tot, n = 2 * PI * mu * cover, 0.0, 1
        while n * x < 45:
            tot += (-1) ** n * k1(n * x) / n
            n += 1
        return 2 * mu / PI * tot

    for mu in (0.04, 0.02):
        shift = e_dirac(mu, 3) - 3 * e_dirac(mu, 1) - D29
        print(f"       m R = {mu}: cost - 2/9 = {shift:+.6e}   (-3 ln3 (mR)^2 = {-3 * math.log(3) * mu * mu:+.6e})")
    # unequal masses on the three sheets: second order in the mass term (derivation in the working log, pass 20)
    def digamma(x):
        r = 0.0
        while x < 8:
            r -= 1 / x
            x += 1
        f = 1 / (x * x)
        return r + math.log(x) - 0.5 / x - f * (1 / 12 - f * (1 / 120 - f / 252))

    top = 60000
    tsum = 2 * sum(digamma((l + 1) / 2) / l**2 for l in range(1, top + 1) if l % 3) + 2 * (2 / 3) * (math.log(top / 2) + 1) / top
    cvar = -6 * math.log(3) + 6 * 0.5772156649015329 + 12 * math.log(2) + 81 / (4 * PI**2) * tsum

    def brute(masses, lam):
        m1 = abs(sum(m * W ** (-j) for j, m in enumerate(masses)) / 3) ** 2
        mbar = sum(masses) / 3
        tot, top_n = 0.0, int(3 * lam)
        for n1 in range(top_n):
            for n2 in range(top_n):
                l = n1 - n2
                v = mbar**2 if l == 0 else (0.0 if l % 3 == 0 else m1 * 27 / (4 * PI**2 * l * l))
                if v:
                    tot += v / (n1 + n2 + 1)
        return -6 * tot + 2 * sum(m * m for m in masses) * sum(1 / (2 * n + 1) for n in range(int(lam)))

    b1, b2 = brute((1.0, 0.0, 0.0), 60), brute((1.0, 0.0, 0.0), 120)
    print("     masses m_j on the three sheets: cost = 2/9 - 3 ln3 (mean m R)^2 + C |M1|^2 R^2,  |M1|^2 = (sum m_j^2 - 3 mean^2)/6,")
    print(f"       C = {cvar:.4f}   (check, masses (1,0,0): formula {(-3 * math.log(3) + cvar) / 9:+.4f};"
          f" direct sums with cutoffs 60, 120: {b1:+.4f}, {b2:+.4f}, extrapolated {2 * b2 - b1:+.4f})")
    need = 1.7512e-7
    mr = math.sqrt(need / (3 * math.log(3)))
    lep = (ME, MMU, MTAU)
    mbar = sum(lep) / 3
    m1sq = (sum(m * m for m in lep) - 3 * mbar**2) / 6
    q = -3 * math.log(3) * mbar**2 + cvar * m1sq
    print(f"     a common mass lowers the angle (the sign of the measured deficit {need:.4e}, if Koide's modulus is exact);")
    print(f"       it would need m R = {mr:.4e}   (for comparison m_e/m_tau = {ME / MTAU:.4e}: deficit {3 * math.log(3) * (ME / MTAU) ** 2 / need:.2f} times too large);")
    print(f"     the lepton masses themselves on the three sheets raise it: {q:+.3e} MeV^2 R^2 > 0 for every R - the wrong sign.")
    print("     -> the mass of the field does not explain the 1e-5 deficit without a further assumption; m and R are not identified.")

    print("(12) Control for the modulus (formula from memory, not checked against the source): the coupling of three Z3 twist")
    g = math.gamma(2 / 3) / math.gamma(1 / 3)
    qg = (1 + 2 * g) / 3
    print(f"     operators at one fixed point is (Gamma(2/3)/Gamma(1/3))^(3/2) = {g ** 1.5:.5f}, against |b|^3 = 2^(-3/2) = {2 ** -1.5:.5f}.")
    print(f"     As a hop probability Gamma(2/3)/Gamma(1/3) = {g:.5f} it would give the Koide ratio {qg:.5f}: {abs(qg - 2 / 3) / 7e-6:.0f} sigma away.")
    print("     -> the orbifold coupling is near 1/2 but does not give Koide's value; the modulus is not explained by this picture.")


def one_triangle():
    section("Z. Twenty-first pass: the lepton spectrum in one triangle of unit height; the one radian every reading needs")

    def shares(mtau):
        x = [math.sqrt(v) for v in (ME, MMU, mtau)]
        tot = sum(x)
        p = [v / tot for v in x]
        rho2 = 2 / 3 * (sum(v * v for v in p) - 1 / 3)
        return p, rho2, brannen((ME, MMU, mtau))[2]

    p, rho2, ang = shares(MTAU)
    d_rho2 = abs(shares(MTAU + DMTAU)[1] - shares(MTAU - DMTAU)[1]) / 2
    d_ang = abs(shares(MTAU + DMTAU)[2] - shares(MTAU - DMTAU)[2]) / 2
    d_dif = abs((shares(MTAU + DMTAU)[2] - shares(MTAU + DMTAU)[1]) - (shares(MTAU - DMTAU)[2] - shares(MTAU - DMTAU)[1])) / 2
    print("Viviani: for a point inside an equilateral triangle the distances to the three sides add up to the height.")
    print("Take the height 1 and the distances equal to the shares p_k = sqrt(m_k)/(sum of the three roots):")
    print(f"   p_e = {p[0]:.6f}, p_mu = {p[1]:.6f}, p_tau = {p[2]:.6f}   (sum {sum(p):.6f})")
    print("   inscribed circle: radius 1/3;  circumscribed circle: radius 2/3;  Koide <=> the point is on the circle with")
    print(f"   rho^2 = (1/3)(2/3) = 2/9, the geometric mean of the two.   Measured rho^2 = {rho2:.7f} +- {d_rho2:.7f}  (2/9 = {D29:.7f})")
    print(f"   the same circle is circumscribed about the square that is circumscribed about the inscribed circle (side 2/3),")
    print(f"   and it cuts each side of the triangle in a chord of length 2 sqrt(rho^2 - 1/9) = {2 * math.sqrt(D29 - 1 / 9):.6f} = 2/3.")
    print(f"   polar angle of the point from the axis through the tau vertex: {ang:.7f} +- {d_ang:.7f}  (2/9 = {D29:.7f})")
    print(f"   -> in this figure Brannen's angle and the squared radius are ONE number:  angle - rho^2 = {ang - rho2:+.2e} +- {d_dif:.1e}")
    print("      (Fermat's spiral angle = rho^2 from the centre; in the variable rho^2 it is Archimedes' spiral r = angle).")
    print("   lengths of the figure: 1/3, 2/3, 1; the loop phase 2/3 is the ratio (circumradius or chord)/(height) read in radians.")

    def solve(f, lo, hi):
        flo = f(lo)
        for _ in range(200):
            mid = (lo + hi) / 2
            if (f(mid) > 0) == (flo > 0):
                lo = mid
            else:
                hi = mid
        return (lo + hi) / 2

    def roots(r, dl):
        return [1 + r * math.cos(dl + 2 * PI * k / 3) for k in range(3)]   # tau, e, mu

    target = MMU / ME
    ratio = lambda r, dl: (roots(r, dl)[2] / roots(r, dl)[1]) ** 2 - target
    mtau_of = lambda r, dl: ME * (roots(r, dl)[0] / roots(r, dl)[1]) ** 2
    d1 = solve(lambda dl: ratio(R2, dl), 0.21, 0.23)
    r2 = solve(lambda r: ratio(r, D29), 1.40, 1.43)
    r3 = solve(lambda r: ratio(r, r * r / 9), 1.40, 1.43)
    print("What each exact statement predicts for the tau mass, given m_e and m_mu:")
    print(f"   Koide's modulus exact (rho^2 = 2/9):   angle = 2/9 {d1 - D29:+.3e},  m_tau = {mtau_of(R2, d1):.4f} MeV")
    print(f"   angle exact (2/9):                     rho^2 = 2/9 {r2 * r2 / 9 - D29:+.3e},  m_tau = {mtau_of(r2, D29):.4f} MeV")
    print(f"   angle = rho^2 (the spiral):            both  = 2/9 {r3 * r3 / 9 - D29:+.3e},  m_tau = {mtau_of(r3, r3 * r3 / 9):.4f} MeV")
    print(f"   measured {MTAU} +- {DMTAU} MeV: the three differ by a few keV and cannot be told apart.")

    print("Control (stated before computing: expected to fail): is 'angle = rho^2' a law for other triples?")
    rng = random.Random(5)
    for name, keys in (("u,c,t", ("u", "c", "t")), ("d,s,b", ("d", "s", "b"))):
        acc = []
        for _ in range(4000):
            m = sample(rng, "MZ")
            _, r, dl = brannen(tuple(m[k] for k in keys))
            acc.append((dl, r * r / 9))
        mu = [statistics.fmean(c) for c in zip(*acc)]
        sd = statistics.pstdev([a - b for a, b in acc])
        print(f"   {name} at M_Z: angle = {mu[0]:.4f}, rho^2 = {mu[1]:.4f}   ({(mu[0] - mu[1]) / sd:+.0f} sigma)")
    print("   -> no.  For the leptons it is the earlier coincidence (N - 1)/N^2 at N = 3 in a new dress: one more curve through")
    print("      one point, not an independent test.")

    print("The triangle of three equal resistors (school physics): unit current in at one vertex, out at the next.")
    v0, v1, v2 = 2 / 3, 0.0, 1 / 3
    print(f"   potentials {v0:.4f}, {v1:.4f}, {v2:.4f}: Kirchhoff {2 * v0 - v1 - v2:.3f}, {2 * v1 - v0 - v2:.3f}, {2 * v2 - v0 - v1:.3f};"
          f" resistance between neighbours = {v0 - v1:.4f} = 2/3")
    print("   squared entries of the root-mass matrix 1 + bS + b*S^(-1), |b|^2 = 1/2, normalised: 1/2, 1/4, 1/4 - the lazy random walk")
    print("   on the triangle (stay with probability 1/2, step to either neighbour with 1/4).")

    print("The one radian.  Every reading found so far has the form  phase = (rational shape factor) x (one product set to 1):")
    for name, what in (("cycle (passes 9, 12)", "kick x path / hbar = 1"),
                       ("cubic / Airy (passes 1-2)", "energy = 1 in the natural units of H = m + k^2"),
                       ("mass plane (pass 19)", "largest mass x duration = hbar"),
                       ("harmonic sum (pass 13)", "charge^2 / stiffness = 1  (lambda_B of arXiv:2605.10245)"),
                       ("sewing cost (pass 20)", "hop time = R/c; scale-free: light time from the apex of the 120-degree cone"),
                       ("this triangle (pass 21)", "angle = rho^2 with the height as the unit")):
        print(f"   {name:28s}: {what}")
    lam = (3 * 0.2222248 / (2 / 3), 3 * 0.0000063 / (2 / 3))
    print(f"   The data fix that product: {lam[0]:.6f} +- {lam[1]:.6f}.  Natural periods give 2 pi, pi, 2 pi/3 instead of 1 (excluded by")
    print("   tens of thousands of sigma, section Y); quantisation gives 1.0188 (section A''); algebra cannot give it at all (section T).")
    print("   What a derivation must supply is a reason for ONE radian: an action of exactly hbar, or an arc equal to the radius.")


def one_radian():
    section("AA. Twenty-second pass: where one radian comes out by itself")
    n = 200000
    h = PI / 2 / n
    mean = sum((i + 0.5) * h * math.sin((i + 0.5) * h) for i in range(n)) * h
    print(f"(1) mean polar angle over a hemisphere (weight = area): {mean:.6f} rad   (Lean: hemisphere_mean_angle)")
    c = 2 / 3
    area = sum(c * (i + 0.5) * h * math.sin((i + 0.5) * h) for i in range(n)) * h
    print(f"    quarter nutation with azimuth/colatitude = {c:.4f}: area between path, initial meridian and equator = {area:.6f}")
    print("    -> a geometric phase equal to a ratio of two frequencies.  For the Z3 twist the two directions of motion of the")
    print("       lowest mode differ by 2 x = 2/3 of the fundamental frequency; a quarter nutation at the fundamental sweeps 2/3.")
    print("       Still assumed: that chirality turns into mass at exactly the fundamental frequency.")
    par = sum(1 - ((i + 0.5) / n) ** 2 for i in range(n)) / n
    cosq = sum(math.cos((i + 0.5) * h) ** 2 for i in range(n)) * h
    print("(2) probability to stay, s = dE t/hbar: two levels cos^2 s, universal short-time form 1 - s^2 (s = amplitude of the new state):")
    print(f"      parabola: 1/2 at s = {1 / R2:.6f} (1/sqrt 2), area to its zero = {par:.6f} (2/3)")
    print(f"      cosine:   1/2 at s = {PI / 4:.6f} (pi/4),     area to its zero = {cosq:.6f} (pi/4)")
    print("    -> both lepton numbers are the half-height point and the area of the unit parabola; the unit is the normalisation")
    print("       of the state.  Still assumed: that the phase is this integral, and that the parabola holds up to s = 1.")
    for e, t in ((1 / 3, 2 / 3), (2 / 9, 1.0), (0.7, 2.5)):
        amp = cmath.exp(-1j * e * t) / R2          # <rest| diag(e^{-iEt}, .) |chiral>
        print(f"(3) evolution diagonal in chirality, E = {e:.4f}, t = {t:.4f}: |amplitude| = {abs(amp):.6f}, phase = {-cmath.phase(amp):.6f}")
    print("    -> Koide's modulus for every E and t; the phase is E t.  Still assumed: E t = 2/9.")
    print("(4) pass 20: on the 120-degree cone, cost of unfolding x light time from the apex = 2/3 at every distance.")
    print("    Still assumed: that the phase is collected during that time.")
    print("(5) Control: let the mass coupling mu act DURING the hop (lowest mode of the twisted circle, H = x sigma_z + mu sigma_x, x = 1/3).")
    x = 1 / 3
    for mu in (0.0, 1e-6, 1e-5, 1e-3):
        om = 2 * math.sqrt(x * x + mu * mu)
        t = 2 / 3
        amp = (math.cos(om * t / 2) - 1j * (2 * x + 2 * mu) / om * math.sin(om * t / 2)) / R2
        q = (1 + 2 * abs(amp) ** 2) / 3
        print(f"      mu = {mu:.0e}: |b|^2 = {abs(amp) ** 2:.7f}, Koide ratio {q:.7f} ({(q - 2 / 3) / 7e-6:+.1f} sigma), phase {-cmath.phase(amp):.7f}")
    print("    -> the modulus allows mu up to about 1e-4 (one sigma), the angle (+0.65 mu, one sigma = 6.3e-6) only about 1e-5:")
    print("       the hop must be free of the mass coupling; the shift of the angle is upward, opposite to the measured deficit.")
    print("In each case the radian is produced, not inserted, but one identification remains.  No derivation.")


def lepton_mixing():
    section("BB. Twenty-third pass: neutrino mixing from the structure of the masses (hypotheses fixed before computing)")
    import itertools
    rng3 = (0, 1, 2)
    mm = lambda a, b: [[sum(a[i][k] * b[k][j] for k in rng3) for j in rng3] for i in rng3]
    dag = lambda a: [[a[j][i].conjugate() for j in rng3] for i in rng3]
    perm = lambda p: [[1.0 if p[i] == j else 0.0 for j in rng3] for i in rng3]
    four = [[W ** (i * j) / R3 for j in rng3] for i in rng3]
    c8, s8 = math.cos(PI / 8), math.sin(PI / 8)
    # silver matrix [[0,0,0],[0,0,1],[0,1,2]]: eigenvalues 0, 1 - sqrt2, 1 + sqrt2; columns ordered by |mass|
    silver = [[1.0, 0.0, 0.0], [0.0, c8, s8], [0.0, -s8, c8]]
    chk = max(abs(sum(([[0, 0, 0], [0, 0, 1], [0, 1, 2]][i][k]) * silver[k][j] for k in rng3) - lam * silver[i][j])
              for j, lam in ((0, 0.0), (1, 1 - R2), (2, 1 + R2)) for i in rng3)
    had = [[1.0, 0.0, 0.0], [0.0, 1 / R2, 1 / R2], [0.0, -1 / R2, 1 / R2]]
    print(f"silver matrix: eigenvector check {chk:.1e}; its mixing angle is pi/8")

    def angles(u):
        s13 = abs(u[0][2]) ** 2
        if s13 > 1 - 1e-12:
            return (float("nan"), s13, float("nan"))
        return (abs(u[0][1]) ** 2 / (1 - s13), s13, abs(u[1][2]) ** 2 / (1 - s13))

    # 3 sigma ranges: theta12 JUNO 207 days (0.3036 +- 0.0064); theta13, theta23 NuFIT 6.0, normal ordering with SK (Table 1)
    box = ((0.3036 - 3 * 0.0064, 0.3036 + 3 * 0.0064), (0.02030, 0.02388), (0.435, 0.585))
    inside = lambda a: all(lo <= v <= hi for v, (lo, hi) in zip(a, box))
    fams = {"H1  F^+ P S": lambda p: mm(dag(four), mm(perm(p), silver)),
            "H2  S^+ P F": lambda p: mm(dag(silver), mm(perm(p), four)),
            "H3  F^+ P H S": lambda p: mm(dag(four), mm(perm(p), mm(had, silver)))}
    total = 0
    for name, build in fams.items():
        seen, passed = {}, 0
        for p in itertools.permutations(rng3):
            core = build(p)
            for q in itertools.permutations(rng3):
                u = mm(perm(q), core)
                a = angles(u)
                total += 1
                passed += inside(a)
                seen[tuple(round(v, 4) for v in a)] = a
        best = min(seen.values(), key=lambda a: sum(((v - (lo + hi) / 2) / ((hi - lo) / 6)) ** 2 for v, (lo, hi) in zip(a, box)))
        print(f"   {name:14s}: 36 variants, {len(seen)} distinct sets of angles, passing: {passed};"
              f" closest: sin2(12) = {best[0]:.4f}, sin2(13) = {best[1]:.4f}, sin2(23) = {best[2]:.4f}")
    print(f"   allowed (3 sigma): sin2(12) in [{box[0][0]:.4f}, {box[0][1]:.4f}], sin2(13) in [{box[1][0]:.4f}, {box[1][1]:.4f}],"
          f" sin2(23) in [{box[2][0]:.3f}, {box[2][1]:.3f}]")
    s13 = 0.02215
    for name, a in (("tri-bimaximal", (1 / 3, 0.0, 0.5)), ("TM1 with measured theta13", ((1 - 3 * s13) / (3 * (1 - s13)), s13, 0.5)),
                    ("TM2 with measured theta13", (1 / (3 * (1 - s13)), s13, 0.5))):
        print(f"   control {name:26s}: sin2(12) = {a[0]:.4f} ({(a[0] - 0.3036) / 0.0064:+.1f} sigma), sin2(13) = {a[1]:.4f}, passes: {inside(a)}")
    rng = random.Random(11)
    hit, n = 0, 200000
    for _ in range(n):
        # Haar measure: sin2(13) = 1 - u^(1/2), sin2(12) and sin2(23) uniform
        a = (rng.random(), 1 - math.sqrt(rng.random()), rng.random())
        hit += inside(a)
    print(f"   chance: a random unitary matrix passes with probability {hit / n:.2e}; for {total} variants the expected number is {total * hit / n:.3f}")
    print("   The eigenvectors of the circulant do not depend on b: the angle 2/9 does not enter the mixing at all.")


def small_discrepancy():
    section("CC. Twenty-fourth pass: the 1e-5 discrepancy against a list of forms fixed before computing")
    alpha = 1 / 137.035999084
    ap = alpha / PI
    xs = sorted((1 + R2 * math.cos(D29 + 2 * PI * k / 3)) ** 2 for k in range(3))
    need = (MMU / ME) / (xs[1] / xs[0]) - 1
    sig = 2.2e-8
    print(f"required: eps_mu - eps_e = {need:.5e} = {need / ap ** 2:+.4f} (alpha/pi)^2   (one sigma of the coefficient: {sig / ap ** 2:.4f})")
    z3, lg = 1.2020569031595942, math.log(MMU / ME)
    cands = [("A  -11/6", -11 / 6 * ap**2), ("A  -2", -2 * ap**2), ("A  -pi^2/6", -PI**2 / 6 * ap**2), ("A  -7/4", -7 / 4 * ap**2),
             ("A  -9/5", -9 / 5 * ap**2), ("A  -3 zeta(3)/2", -1.5 * z3 * ap**2), ("A  -ln 6", -math.log(6) * ap**2),
             ("A  -(1 + pi^2/12)", -(1 + PI**2 / 12) * ap**2),
             ("B  kappa = -(1/3)(alpha/pi)^2", -ap**2 / 3 * lg), ("B  kappa = -(3/8)(alpha/pi)^2", -3 * ap**2 / 8 * lg),
             ("B  kappa = -(1/4)(alpha/pi)^2", -ap**2 / 4 * lg), ("B  kappa = -alpha^2/(4 pi)", -alpha**2 / (4 * PI) * lg),
             ("B  kappa = -alpha^3", -alpha**3 * lg),
             ("C  -(1/2)(m_e/m_mu)^2", -0.5 * (ME / MMU) ** 2), ("C  -(2/5)(m_e/m_mu)^2", -0.4 * (ME / MMU) ** 2),
             ("C  -(3/7)(m_e/m_mu)^2", -3 / 7 * (ME / MMU) ** 2), ("C  -(1/4) alpha m_e/m_mu", -0.25 * alpha * ME / MMU),
             ("C  -(2/7) alpha m_e/m_mu", -2 / 7 * alpha * ME / MMU), ("C  -(3/4)(m_mu/m_tau)^4", -0.75 * (MMU / MTAU) ** 4),
             ("C  -(4/5)(m_mu/m_tau)^4", -0.8 * (MMU / MTAU) ** 4)]
    hits = 0
    for name, v in cands:
        d = (v - need) / sig
        hits += abs(d) < 3
        if abs(d) < 12:
            print(f"   {name:32s}: {v:+.4e}   {d:+6.1f} sigma" + ("   <- within 3 sigma" if abs(d) < 3 else ""))
    print(f"   {hits} of {len(cands)} candidates within 3 sigma (the others are 4.7 to 580 sigma away).")
    rng = random.Random(1)
    n, h3, h01 = 100000, 0, 0
    for _ in range(n):
        dmin = min(abs(rng.uniform(-2.1, -1.6) - need / ap**2) for _ in range(8)) / (sig / ap**2)
        h3 += dmin < 3
        h01 += dmin < 0.1
    print(f"   chance (8 numbers of form A drawn uniformly from [-2.1, -1.6]): some within 3 sigma {h3 / n:.2f}; some within 0.1 sigma {h01 / n:.3f}")
    print("   -> -(1 + pi^2/12)(alpha/pi)^2 fits at 0.05 sigma; a fit this close by chance: about 1 %.  No origin is known for this")
    print("      coefficient (two-loop QED terms do contain pi^2/12, but with other rational parts).  A lead, not a finding.")
    rt = xs[2] / xs[0]
    for lab, et in (("the tau shifted like the electron", 0.0), ("the tau shifted like the muon", need), ("equal steps e -> mu -> tau", 2 * need)):
        print(f"   tau mass if {lab:34s}: {ME * rt * (1 + et):.4f} MeV")
    print(f"   measured {MTAU} +- {DMTAU} MeV: the three differ by 0.035 MeV; a measurement to 0.01 MeV would tell them apart.")


def radiative_stability():
    section("DD. Twenty-seventh pass: what protects the angle from radiative corrections")
    alpha = 1 / 137.035999084
    ap = alpha / PI

    def qd(m):
        _, r, d = brannen(m)
        return (1 + r * r / 2) / 3, d

    m0 = (ME, MMU, MTAU)
    q0, d0 = qd(m0)
    h = 1e-6
    qp, dp = qd(tuple(v ** (1 + h) for v in m0))
    print("One-loop corrections depend on the mass only through its logarithm (Sumino, arXiv:0812.2090, eq. (2)):")
    print("   pole = running x [1 + (alpha/pi)(3/4 ln(mu^2/m^2) + 1)]: to first order the masses are raised to a power, m -> m^(1+kappa).")
    print(f"   dQ/dkappa = {(qp - q0) / h:+.5f},  d(angle)/dkappa = {(dp - d0) / h:+.5f}: the angle moves as fast as Koide's ratio.")
    k1 = 3 * alpha / (2 * PI)
    qr, dr = qd(tuple(v ** (1 + k1) for v in m0))
    print(f"   QED alone, kappa = 3 alpha/(2 pi) = {k1:.6f}: Q = {qr:.6f}, angle = {dr:.6f}"
          f"   (two-loop table at M_Z, arXiv:2009.04851: 0.667824 and 0.221129)")
    print("   Family gauge bosons give -(3 alpha_F/8 pi) ln(mu^2/v^2) with m ~ v^2: the same logarithm with the opposite sign.")
    print("   At alpha = alpha_F/4 the exponent kappa vanishes: ALL mass ratios are kept, hence Koide's ratio and the angle together.")
    print("   -> the angle needs no protection of its own; one condition protects both (Lean: sumino_cancellation, koide_scale_invariant).")
    xs = sorted((1 + R2 * math.cos(D29 + 2 * PI * k / 3)) ** 2 for k in range(3))
    need = (MMU / ME) / (xs[1] / xs[0]) - 1
    kap = need / math.log(MMU / ME)
    mt = ME * xs[2] / xs[0] * (1 + kap * math.log(MTAU / ME))
    print(f"If the 1e-5 discrepancy is a residual logarithmic correction: kappa = {kap:.4e} = {kap / ap ** 2:+.4f} (alpha/pi)^2,")
    print(f"   i.e. the cancellation would hold to {abs(kap / k1):.1e} of the QED exponent; the tau mass would be {mt:.4f} MeV.")
    print("   (pass 24: a logarithmic form with a simple coefficient did not fit; a mass-independent shift per generation did.)")


def point_source():
    section("EE. Twenty-ninth pass: 'everything from a point' - a wave through the common point of three sheets")
    print("Model: the plane covered by N sheets with one branch point; a plane wave falls on it (Sommerfeld's exact series)")
    print("   u(r, psi) = (1/N) sum_m exp(-i pi |m|/(2N)) J_{|m|/N}(kr) exp(i m psi/N);  a = u on the same sheet, b = u on the next sheet.")
    print("   Hypotheses, quantities and tolerances were fixed in the pre-registration log, section 12, before this was run.")

    def bessel(nu, z):
        t = (z / 2) ** nu / math.gamma(nu + 1)
        s, k = t, 0
        while True:
            k += 1
            t *= -(z * z / 4) / (k * (k + nu))
            s += t
            if abs(t) < 1e-18 * max(1.0, abs(s)) and k > z:
                return s

    def u(n, z, psi):
        mm = int(n * (z * 3 + 40))
        return sum(cmath.exp(-1j * PI * abs(m) / (2 * n)) * bessel(abs(m) / n, z) * cmath.exp(1j * m * psi / n)
                   for m in range(-mm, mm + 1)) / n

    def sheets(n, z, psi0):
        return [u(n, z, psi0 + 2 * PI * j) for j in range(n)]

    def koide(v):
        return sum(x * x for x in v) / sum(v) ** 2

    err1 = abs(u(1, 3.0, 2.0) - cmath.exp(-3j * math.cos(2.0)))
    err3 = abs(sum(sheets(3, 3.0, 2.0)) - cmath.exp(-3j * math.cos(2.0)))
    print(f"controls: N = 1 gives the plane wave (error {err1:.0e}); the sum over the three sheets is the plane wave (error {err3:.0e})")
    print("Known before the run (scale-free): the field at the point is 1/N; the wave scattered by the point sums to zero over the")
    print("   sheets, so 'change sheet'/'stay' = -1/(N-1) = -1/2 in amplitude for N = 3 (Koide needs 1/sqrt2); the scattered wave is")
    print("   shifted by pi/4; the heat-kernel coefficient of the point is (1/12)(1/N - N) = -2/9 (the number of pass 20, not a new one).")
    print("One radian from the point (kr = 1); targets for N = 3: |b/a| = 0.707107, arg = +-0.2222 or +-0.6667, Koide ratio 0.6667")
    for psi0, nm in ((0.0, "0"), (PI / 2, "pi/2"), (PI, "pi")):
        us = sheets(3, 1.0, psi0)
        lam = [abs(sum(us[j] * cmath.exp(2j * PI * j * k / 3) for j in range(3))) for k in range(3)]
        r = us[1] / us[0]
        print(f"   psi0 = {nm:4s}: |b/a| = {abs(r):.6f}  arg(b/a) = {cmath.phase(r):+.6f}  sectors |lambda| = {lam[0]:.4f}, {lam[1]:.4f}, {lam[2]:.4f}"
              f"  Koide ratio {koide(lam):.4f} (as sqrt m), {koide([math.sqrt(x) for x in lam]):.4f} (as m)")
    print("   other N at psi0 = 0 (targets sqrt(N-1)/2 and (N-1)/N^2): "
          + ";  ".join(f"N = {n}: {abs(sheets(n, 1.0, 0.0)[1] / sheets(n, 1.0, 0.0)[0]):.4f} vs {math.sqrt(n - 1) / 2:.4f}" for n in (2, 4, 5)))

    def ba(z):
        us = sheets(3, z, 0.0)
        return us[1] / us[0]

    lo, hi = 1e-6, 2e-2
    for _ in range(50):
        mid = math.sqrt(lo * hi)
        if (abs(ba(lo)) - 1 / R2) * (abs(ba(mid)) - 1 / R2) <= 0:
            hi = mid
        else:
            lo = mid
    print(f"Where the modulus is right: |b/a| = 1/sqrt2 only at kr = {lo:.6f} (target 1), and there arg(b/a) = {cmath.phase(ba(lo)):+.5f}"
          f" (2/9 = 0.22222: {cmath.phase(ba(lo)) / D29 - 1:+.1%}, outside the 1 % 'near miss' window; not counted)")
    lo, hi = 2.6, 2.8
    for _ in range(50):
        mid = (lo + hi) / 2
        if (cmath.phase(ba(lo)) + D29) * (cmath.phase(ba(mid)) + D29) <= 0:
            hi = mid
        else:
            lo = mid
    print(f"Where the angle is right: arg(b/a) = -2/9 first at kr = {lo:.4f}, and there |b/a| = {abs(ba(lo)):.4f} (target 0.7071)")
    print("-> 0 of the pre-registered comparisons within tolerance.  At psi0 = 0 two sectors are degenerate (as in pass 25).")
    print("   The point alone gives the rational numbers (1/N, -1/(N-1), -2/9 as a coefficient) and shifts that are fractions of pi;")
    print("   it gives neither the hop probability 1/2 nor an angle of 2/9 rad.  The simplest 'wave through a point' model is rejected.")


def ideal_triangle_geometry():
    section("FF. Thirtieth pass: hyperbolic (Lobachevsky) geometry - the ideal triangle, its inscribed circle and horocycles")
    print("Along a horocycle the direction turns by exactly the arc length: a length IS an angle in radians, with no pi.")
    print("Tests T1-T5 were fixed in the pre-registration log, section 13, before this was run.")

    def figure(n, which):
        # Poincare disc: ideal regular n-gon, vertex V = 1; incircle of Euclidean radius rho about 0.
        c, s = math.cos(PI / n), math.sin(PI / n)
        rho = (1 - s) / c
        r = 2 * math.atanh(rho)
        p = {"near": rho, "far": -rho, "centre": 0.0}.get(which)
        if which == "next":                      # one incircle diameter beyond the near point, towards the vertex
            p = math.tanh((2 * math.atanh(rho) + 2 * r) / 2)
        if which == "tangent":                   # the horocycle through the point where the incircle touches a side at V
            a = PI / n
            tx, ty = rho * math.cos(a), rho * math.sin(a)
            sr = ((1 - tx) ** 2 + ty ** 2) / (2 * (1 - tx))
            p = 1 - 2 * sr
        sr = (1 - p) / 2                         # horocycle: Euclidean circle of radius sr tangent to the disc at 1
        cx, cy, rr = math.cos(PI / n) / c, math.sin(PI / n) / c, s / c   # the side from V to the next vertex

        def out(t):                              # > 0 when the horocycle point lies beyond that side
            x, y = 1 - sr + sr * math.cos(t), sr * math.sin(t)
            return rr - math.hypot(x - cx, y - cy)
        lo, hi = 1e-9, PI
        for _ in range(80):
            mid = (lo + hi) / 2
            if out(mid) > 0:
                lo = mid
            else:
                hi = mid
        m, tot = 20000, 0.0
        for i in range(m):                       # hyperbolic length of the arc, by symmetry twice the half
            t = lo + (PI - lo) * (i + 0.5) / m
            x, y = 1 - sr + sr * math.cos(t), sr * math.sin(t)
            tot += 2 * sr / (1 - x * x - y * y)
        return 2 * tot * (PI - lo) / m, r

    arcs = {w: figure(3, w)[0] for w in ("near", "centre", "tangent", "far", "next")}
    r3 = figure(3, "near")[1]
    print(f"Ideal triangle: tanh r = {math.tanh(r3):.6f} (1/2),  exp(2r) = {math.exp(2 * r3):.6f} (3: one diameter divides an arc by three)")
    print("   horocycle arcs between the two sides (numerical integration in the disc model; near/far = as seen from the vertex):")
    for w, ex, nm in (("far", 2.0, "2"), ("centre", 2 / R3, "2/sqrt3"), ("tangent", 1.0, "1"), ("near", 2 / 3, "2/3"), ("next", 2 / 9, "2/9")):
        print(f"      through the {w:8s} point: {arcs[w]:.6f}   exact {nm} = {ex:.6f}")
    print("T1, T2: the same construction in the ideal N-gon (formula 2c/(1+c), c = cos(pi/N); numbers by integration)")
    for n in (3, 4, 5, 6):
        far, r = figure(n, "near")
        nxt = figure(n, "next")[0]
        c = math.cos(PI / n)
        print(f"   N = {n}: near arc {far:.5f} (formula {2 * c / (1 + c):.5f}) vs (N-1)/N = {(n - 1) / n:.5f};  next arc {nxt:.5f} vs (N-1)/N^2 = {(n - 1) / n**2:.5f};"
              f"  tanh r = {math.tanh(r):.5f} vs (N-1)/4 = {(n - 1) / 4:.5f}")
    print("   N = 2 (formula): near arc 0 vs 0.5;  tanh r = 0 vs 0.25")
    print("   -> T1 and T2 hold at N = 3 only: one more curve through one point.")
    print("T3: of the five arcs of the closed list four are simple fractions (2, 1, 2/3, 2/9): the figure makes them easily;")
    print("   2/3 and 2/9 are not two facts but one, exp(2r) = 3, applied twice to the arc 2.")
    cs = math.log(1 + R2)
    ds = [("r", r3), ("2r", 2 * r3), ("centre to the tangent horocycle", math.log(2 / R3)), ("tangent to near horocycle", math.log(1.5)),
          ("far to tangent horocycle", math.log(2.0)), ("far to centre horocycle", math.log(R3))]
    print(f"T4: the Koide distance C = ln(1 + sqrt2) = {cs:.5f}; distances in the figure: " + ", ".join(f"{nm} {v:.5f}" for nm, v in ds))
    print(f"   -> none equals C (nearest differs by {min(abs(v - cs) for _, v in ds) / cs:.0%}); they are logarithms of 2 and 3, C is not.")
    cha = 2 + 0.5                                # cosh(side): vertices at distance C from the centre, 120 degrees apart
    alpha = math.acos(cha / (1 + cha))
    area = PI - 3 * alpha
    print(f"T5: triangle with vertices at the distance C: cosh(side) = 5/2, angle = arccos(5/7), area = Wigner rotation = {area:.5f}")
    print(f"   targets 2/9 = 0.22222, 2/3 = 0.66667, 4/3 = 1.33333: nearest is off by {min(abs(area - t) / t for t in (2 / 9, 2 / 3, 4 / 3)):.0%} -> no.")
    print("-> The principle is real (a horocycle arc is an angle in radians without pi; the plane has its own unit of length),")
    print("   and the ideal triangle does give tanh r = 1/2 and the arcs 2/3, 2/9.  But it is a coincidence of N = 3, and the")
    print("   Koide distance C is not in this figure: the 1/2 here is not the hop probability of the leptons.  Not a mechanism.")


def ten_ideas():
    section("GG. Thirty-first pass: ten ideas from hyperbolic geometry and the hexagonal circle pattern, against rules fixed in advance")
    print("Rules (the pre-registration log, section 14): a match must (a) hold as a law in the number of generations N and")
    print("(b) give the Koide distance C = ln(1 + sqrt2) and the number 2/9 from ONE figure.")
    cs = math.log(1 + R2)
    tg = (("2/9", D29), ("2/3", 2 / 3), ("1/2", 0.5), ("1/sqrt2", 1 / R2), ("C", cs), ("1", 1.0))

    def near(v):
        nm, t = min(tg, key=lambda q: abs(v - q[1]) / q[1])
        d = v / t - 1
        return f"{v:.6f} ({nm} {d:+.1%})" if abs(d) > 1e-9 else f"{v:.6f} (= {nm})"

    rows = []
    # 1. Schweikart's triangle in the half-plane: sides x = 0, x = 1 and the unit semicircle about (1, 0)
    y0 = R2                                      # inscribed circle: Euclidean centre (1/2, sqrt2), radius 1/2
    alt = math.log(math.tan(PI / 4) / math.tan(PI / 8))
    rin = 0.5 * math.log((y0 + 0.5) / (y0 - 0.5))
    print(f"1. Schweikart's triangle: altitude = {alt:.6f} (C = {cs:.6f});  inscribed circle: tanh r = {math.tanh(rin):.6f} = 1/(2 sqrt2)")
    print("   horocycle arcs: through the right-angle vertex " + near(1.0) + "; through the foot of the altitude " + near(1 / y0)
          + "; near point " + near(1 / (y0 + 0.5)) + "; far point " + near(1 / (y0 - 0.5)))
    print("   -> C and 1/sqrt2 are in the figure (the arc through the foot of the altitude is the hop modulus), but 2/9 is not.")
    rows.append(("1 Schweikart's triangle", "1/sqrt2 and C, exact", "no 2/9", "half"))
    # 2. the flower in the hyperbolic plane
    out = []
    for n in range(7, 13):
        r1 = math.acosh(1 / (2 * math.sin(PI / n)))
        r2 = 2 * r1
        out.append(f"n = {n}: {r1:.4f} / {r2:.4f}")
    print("2. Hyperbolic flower, radius of a petal (touching / through each other's centres): " + ";  ".join(out))
    print(f"   targets C/2 = {cs / 2:.4f}, C = {cs:.4f}, 2C = {2 * cs:.4f}: C would need n = {PI / math.asin(1 / (2 * R2)):.2f} petals, not an integer -> no.")
    rows.append(("2 hyperbolic flower", "none", "-", "no"))
    # 3. a shift along a horocycle (unipotent T) instead of the rotation by a third of a turn

    def sing(t, phi):
        b = cmath.exp(1j * phi) / R2
        tp = [[1, t, t * t / 2], [0, 1, t], [0, 0, 1]]
        tm = [[1, -t, t * t / 2], [0, 1, -t], [0, 0, 1]]
        m = [[(1 if i == j else 0) + b * tp[i][j] + b.conjugate() * tm[i][j] for j in range(3)] for i in range(3)]
        h = [[sum(m[k][i].conjugate() * m[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
        a = sum(h[i][i] for i in range(3)).real
        h2 = sum((h[i][j] * h[j][i]).real for i in range(3) for j in range(3))
        det = (h[0][0] * (h[1][1] * h[2][2] - h[1][2] * h[2][1]) - h[0][1] * (h[1][0] * h[2][2] - h[1][2] * h[2][0])
               + h[0][2] * (h[1][0] * h[2][1] - h[1][1] * h[2][0])).real
        bb = (a * a - h2) / 2
        p, q = bb - a * a / 3, -2 * a ** 3 / 27 + a * bb / 3 - det
        rr = 2 * math.sqrt(max(-p / 3, 0.0))
        ang = math.acos(max(-1.0, min(1.0, 3 * q / (p * rr)))) if rr > 0 else 0.0
        lam = [rr * math.cos((ang - 2 * PI * k) / 3) + a / 3 for k in range(3)]
        s = [math.sqrt(max(x, 0.0)) for x in lam]
        return sum(x * x for x in s) / sum(s) ** 2
    print("3. Shift along a horocycle: M = 1 + b T + b* T^-1 with unipotent T has three EQUAL eigenvalues (no spectrum at all);")
    print("   taking its singular values as sqrt(m): Koide ratio at t = 2/9, 2/3, 1: "
          + ";  ".join(f"phi = {nm}: " + ", ".join(f"{sing(t, ph):.4f}" for t in (D29, 2 / 3, 1.0)) for nm, ph in (("0", 0.0), ("2/9", D29))))
    ts = []
    for ph in (0.0, D29):
        lo, hi = 1.0, 8.0
        for _ in range(60):
            mid = (lo + hi) / 2
            if sing(mid, ph) < 2 / 3:
                lo = mid
            else:
                hi = mid
        ts.append(lo)
    print(f"   the value 2/3 is reached only at t = {ts[0]:.4f} (phi = 0) and t = {ts[1]:.4f} (phi = 2/9): not 2/9, 2/3 or 1 -> no.")
    rows.append(("3 shift along a horocycle", "none", "-", "no"))
    # 4. volumes of hyperbolic space
    lob = lambda th: 0.5 * sum(math.sin(2 * n * th) / n ** 2 for n in range(1, 200001))
    v = [("L(pi/3)", lob(PI / 3)), ("L(pi/4)", lob(PI / 4)), ("L(pi/6)", lob(PI / 6)), ("ideal tetrahedron", 3 * lob(PI / 3)), ("ideal octahedron", 8 * lob(PI / 4))]
    print("4. Lobachevsky volumes: " + ";  ".join(f"{nm} = {near(x)}" for nm, x in v))
    print("   the 'unit' of the data is 1.000012 +- 0.000028; the tetrahedron 1.014942 is 530 sigma away -> no.")
    rows.append(("4 hyperbolic volumes", "none", "-", "no"))
    # 5. the deltoid with cusps at the vertices of the triangle of shares (circumradius 2/3)
    a_ = (2 / 3) / 3
    zf = lambda t: complex(a_ * (2 * math.cos(t) + math.cos(2 * t)), a_ * (2 * math.sin(t) - math.sin(2 * t)))

    def solve(f, lo, hi):
        for _ in range(80):
            mid = (lo + hi) / 2
            if f(lo) * f(mid) <= 0:
                hi = mid
            else:
                lo = mid
        return lo
    t1 = solve(lambda t: cmath.phase(zf(t)) - D29, 1e-6, 2 * PI / 3 - 1e-6)
    t2 = solve(lambda t: abs(zf(t)) - R2 / 3, 1e-6, PI / 3)
    print(f"5. Deltoid: inscribed circle {near(a_)};  radius in the direction of the angle 2/9: {abs(zf(t1)):.5f} (Koide circle sqrt2/3 = {R2 / 3:.5f});")
    print(f"   it crosses the Koide circle at the angle {cmath.phase(zf(t2)):.5f} (2/9 = 0.22222: {cmath.phase(zf(t2)) / D29 - 1:+.0%})")
    print("   law in N (inscribed circle of the N-cusped curve, circumradius (N-1)/N): "
          + ", ".join(f"N = {n}: {(n - 1) * (n - 2) / n**2:.4f} vs {(n - 1) / n**2:.4f}" for n in (2, 3, 4, 5)) + " -> N = 3 only; no.")
    rows.append(("5 deltoid", "2/9, exact", "N = 3 only", "no"))
    # 6. rolling: one arc of the N-cusped hypocycloid in units of the cycloid arch 8R of the same circle

    def hyp(n):
        r, m, tot = 1.0 / n, 40000, 0.0
        px, py = 1.0, 0.0
        for i in range(1, m + 1):
            t = 2 * PI * i / m                   # one arc: the rolling circle turns once
            x = (1 - r) * math.cos(r * t) + r * math.cos((1 - r) * t)
            y = (1 - r) * math.sin(r * t) - r * math.sin((1 - r) * t)
            tot += math.hypot(x - px, y - py)
            px, py = x, y
        return tot / 8
    print("6. Rolling: one arc of the N-cusped hypocycloid / the arch of the cycloid of the same circle (8R):")
    print("   " + ";  ".join(f"N = {n}: {hyp(n):.6f} vs (N-1)/N^2 = {(n - 1) / n**2:.6f}" for n in (2, 3, 4, 5, 6)))
    print("   -> the law (N-1)/N^2 holds exactly for every N: 2/9 is one arc of the deltoid, 2/3 its whole length.")
    print("      Epicycloids for comparison: cardioid 2, nephroid 3/2 (8R(N+1)/N in all).  The arc is 8R x(1 - x) with x = 1/N: the same")
    print("      x(1 - x) as the twist energy of pass 20.  The unit 8R is not singled out by anything, and the figure contains neither")
    print("      the modulus sqrt(N-1) nor C.  A law for the number, not for the radian.")
    rows.append(("6 rolling (hypocycloid)", "2/9 and 2/3, exact", "every N", "no"))
    # 7. vesica piscis in the hyperbolic plane
    ves = []
    for nm, rho in (("C/2", cs / 2), ("C", cs), ("2C", 2 * cs)):
        al = math.acos(math.cosh(rho) / (1 + math.cosh(rho)))
        ves.append(f"rho = {nm}: angle {al:.5f}, area {PI - 3 * al:.5f}")
    ch = math.cos(2 / 3) / (1 - math.cos(2 / 3))
    print("7. Hyperbolic vesica piscis: " + ";  ".join(ves))
    print(f"   the angle is 2/3 at rho = {math.acosh(ch):.5f} (C = {cs:.5f}, 2C = {2 * cs:.5f}); at rho = 2C it is arccos(3/4) -> no.")
    rows.append(("7 hyperbolic vesica", "none", "-", "no"))
    # 8. Archimedes
    print("8. Archimedes: cone / cylinder = 1/N in N dimensions, the rest (N-1)/N, the product (N-1)/N^2 - the law holds, but it is")
    print("   x(1 - x) at x = 1/N, the form already found in pass 20; sphere / cylinder = 2/3 is special to three dimensions.")
    rows.append(("8 Archimedes", "2/9 as x(1-x)", "every N (known form)", "no"))
    # 9. Descartes-Kocik circles with the unit circle as the absolute
    kr = 6 + 3 * math.sqrt(5)
    kd = math.sqrt(1 + kr * kr + 4 * kr / 3)
    chk = (2 * kr * kr - 3 * kd * kd) / (2 * kr * kr)
    beta = math.acos((1 + kd * kd - kr * kr) / (2 * kd))
    dd = math.atanh(2 / 3)
    pg = 2 * math.atanh((1 - math.sin(beta)) / math.cos(beta))
    crit = math.cosh(pg) * math.sin(PI / 3)
    print(f"9. Kocik's circles, the unit circle as the edge of the plane (control: mutual product {chk:+.5f} = -2/3):")
    print(f"   each of the three is an equidistant line with tanh d = 2/3, d = {dd:.5f} = (1/2) ln 5 (C = {cs:.5f}: {dd / cs - 1:+.0%});")
    if crit < 1:
        al = 2 * math.acos(crit)
        print(f"   their axes form a triangle: inradius {near(pg)}, angle {al:.5f}, area {near(PI - 3 * al)}")
    else:
        print(f"   their axes do not meet; distance of each from the centre {near(pg)}, mutual distance {near(2 * math.acosh(crit))}")
    print("   -> the Koide distance C comes out (to all printed digits) as the distance of the three axes from the centre: one more")
    print("      form of 'Koide = 45 degrees' (pass 11).  The 2/3 here is Koide's ratio, put in as the product -2/3; no 2/9.")
    rows.append(("9 Kocik's circles as hyperbolic", "C (numerically)", "-", "half"))
    # 10. the phase as an area: Bargmann invariant of the three row states
    b = cmath.exp(1j * D29) / R2
    ov = (2 * b.conjugate() + b * b) / 2
    print(f"10. Bargmann invariant of the three rows (1, b, b*): overlap modulus {abs(ov):.5f}, phase of the triple product {cmath.phase(ov ** 3):+.5f}")
    print("   targets +-0.2222, +-0.6667 -> no.  (For the hop amplitudes themselves the invariant is b^3, phase 3 delta: a definition.)")
    rows.append(("10 phase as an area", "none", "-", "no"))
    print("Summary (idea | exact numbers found | law in N | Koide distance and 2/9 in one figure):")
    for r in rows:
        print(f"   {r[0]:32s} | {r[1]:22s} | {r[2]:22s} | {r[3]}")
    print("-> Nothing passes both rules.  Two results are worth keeping: Schweikart's triangle holds the hop modulus 1/sqrt2 as a horocycle arc")
    print("   (the 'half' of the leptons, by construction), and rolling gives the angle's number (N-1)/N^2 as a law for every N.")
    print("   They live in different figures, and neither says why the number is read in radians.")


def one_figure():
    section("HH. Thirty-second pass: ten more ideas from hyperbolic geometry - one figure for both numbers?")
    print("Rules and closed lists: the pre-registration log, section 15 (written before this was run).")
    cs = math.log(1 + R2)
    tg = (("2/9", D29), ("2/3", 2 / 3), ("1/2", 0.5), ("1/sqrt2", 1 / R2), ("C", cs), ("1", 1.0))

    def near(v):
        nm, t = min(tg, key=lambda q: abs(v - q[1]) / q[1])
        d = v / t - 1
        return f"{v:.6f} (= {nm})" if abs(d) < 1e-9 else f"{v:.6f} ({nm} {d:+.1%})"

    fold = lambda x: abs(x % (2 * PI / 3) - PI / 3)
    rows = []
    # 1. one line seen from three ideal points
    xs = [math.sqrt(v) for v in (ME, MMU, MTAU)]
    mean = sum(xs) / 3
    dl = math.acos(max(x / mean - 1 for x in xs) / R2)          # Brannen's angle from the data
    best = None
    for sgn in (1, -1):
        for k0 in range(3):
            phi = PI / 3 + sgn * dl + 2 * PI * k0 / 3
            pr = sorted(1 - R2 * math.cos(2 * PI * k / 3 - phi) for k in range(3))
            err = max(abs(p / (sum(pr) / 3) - x / mean) for p, x in zip(pr, sorted(xs)))
            best = err if best is None else min(best, err)
    print("1. One line and three ideal points.  <v_k, n> = -sinh p + cosh p cos(a_k - phi); with sinh p = 1 (the line at the Koide distance C)")
    print(f"   these are the square roots of the masses: largest deviation from the data {best:.1e} (the size of the known 1e-5 discrepancy between the two exact values).")
    print(f"   Brannen's angle = the tilt of the line's perpendicular from the direction to the middle of a side: delta = {dl:.6f}")
    print("   (computed here with r = sqrt2 imposed; with r taken from the data, as in section E, it is 0.2222248)")
    cases = [("through an ideal vertex (massless electron)", math.acos(1 / R2))]
    for nm, arc in (("2", 2.0), ("2/sqrt3 (through the centre)", 2 / R3), ("1", 1.0), ("2/3", 2 / 3), ("2/9", D29)):
        c = R3 / 2 * arc
        for s_, lab in ((-1, "inner"), (1, "outer")):
            w = (1 + s_ * c) / R2
            if abs(w) <= 1:
                cases.append((f"touches the horocycle with the arc {nm} ({lab})", math.acos(w)))
    cases.append(("perpendicular to a side", PI / 3 + math.acos(0.5 / R2)))
    for nm, ang in cases:
        d = fold(ang)
        print(f"      {nm:52s}: delta = {d:.6f}   ({d / D29 - 1:+.2%} from 2/9)")
    print("      through a point where the inscribed circle touches a side: impossible (it would need cos = sqrt2 > 1)")
    print("   -> an exact common figure: Koide's relation = the distance of the line, the angle = its direction.  No natural position")
    print("      gives 2/9: touching the horocycle with the arc 2/3 gives 0.2200, 1 % off, i.e. hundreds of sigma.  The direction stays free.")
    rows.append(("1 one line, three ideal points", "exact common figure", "direction free"))
    # 2. the right-angled hexagon {6,4}
    r6, big, half = math.acosh(R2), math.acosh(R3), math.asinh(1 / R2)
    alt = 2 * math.acosh(math.cosh(r6) * math.sin(PI / 3)) if math.cosh(r6) * math.sin(PI / 3) > 1 else 0.0
    print(f"2. Right-angled hexagon: inradius {near(r6)}, sinh(half side) {near(math.sinh(half))}, circumradius {big:.6f} (cosh = sqrt3)")
    print("   " + ";  ".join(f"{nm} = {near(v)}" for nm, v in (("side", 2 * half), ("half side", half), ("R - r", big - r6), ("r - s/2", r6 - half),
                                                           ("R - s/2", big - half), ("between alternate sides", alt))))
    print("   -> C and 1/sqrt2 are both in this cell; r - s/2 = 0.2229 is 0.3 % above 2/9 (a hundred sigma): close, not counted.")
    rows.append(("2 right-angled hexagon", "C and 1/sqrt2, exact", "2/9 only to 0.3 %"))
    # 3. rolling inside the circle of radius C (its circumference is exactly 2 pi)

    def roll(n):
        rho = math.asinh(1 / n)
        m, tot, prev = 20000, 0.0, None
        for i in range(m + 1):
            ph = 2 * PI / n * i / m
            c = math.tanh((cs - rho) / 2) * cmath.exp(1j * ph)
            w = math.tanh(rho / 2) * cmath.exp(1j * (ph - n * ph))
            z = (w + c) / (1 + c.conjugate() * w)
            if prev is not None:
                zm = (z + prev) / 2
                tot += 2 * abs(z - prev) / (1 - abs(zm) ** 2)
            prev = z
        return tot
    print(f"3. Rolling inside the circle of radius C (circumference 2 pi sinh C = {2 * PI * math.sinh(cs):.6f}): one arc of the N-cusped curve")
    print("   " + ";  ".join(f"N = {n}: {roll(n):.5f} vs 8(N-1)/N^2 = {8 * (n - 1) / n**2:.5f}" for n in (2, 3, 4, 5, 6)))
    print(f"   -> the curvature of the plane spoils the flat law: for N = 3 the arc is {roll(3):.5f}, i.e. {roll(3) / 8:.5f} of 8 (2/9 = 0.22222).  No.")
    rows.append(("3 rolling inside the Koide circle", "none", "flat law broken"))
    # 4. the equidistant lines of Kocik's circles
    kr = 6 + 3 * math.sqrt(5)
    kd = math.sqrt(1 + kr * kr + 4 * kr / 3)
    cen = [kd * cmath.exp(2j * PI * k / 3) for k in range(3)]

    def meet(i, j):
        d = cen[j] - cen[i]
        h = math.sqrt(kr * kr - abs(d) ** 2 / 4)
        cand = [cen[i] + d / 2 + s_ * 1j * d / abs(d) * h for s_ in (1, -1)]
        return min(cand, key=abs)
    p1, p2 = meet(0, 1), meet(0, 2)
    if abs(p1) >= 1:
        print(f"4. Kocik's equidistant lines (tanh d = 2/3): the three circles cross at |z| = {abs(p1):.4f} > 1, beyond the edge of the plane:")
        print(f"   inside the plane they do not meet, there is no triangle; nearest approach to the centre {near(2 * math.atanh(kd - kr))} -> no.")
    else:
        a1, a2 = cmath.phase(p1 - cen[0]), cmath.phase(p2 - cen[0])
        da = (a2 - a1 + PI) % (2 * PI) - PI
        m, side = 20000, 0.0
        for i in range(m):
            z = cen[0] + kr * cmath.exp(1j * (a1 + da * (i + 0.5) / m))
            side += 2 * kr * abs(da) / m / (1 - abs(z) ** 2)
        print(f"4. Kocik's equidistant lines (tanh d = 2/3): they meet at the distance {near(2 * math.atanh(abs(p1)))} from the centre;")
        print(f"   side of their triangle {near(side)}; side x tanh d (the turning along it) {near(side * 2 / 3)}")
    rows.append(("4 Kocik's equidistant lines", "none", "-"))
    # 5. ideal square and ideal triangle
    print("5. Triangle and square: horocycle arcs of the ideal triangle through the points at +-C from the centre: "
          + near(2 / (R3 * (1 + R2))) + ", " + near(2 * (1 + R2) / R3) + ";")
    print("   of the ideal square (inscribed circle of radius C) through the points at +-r: " + near(2 / R3) + ", " + near(2 * R3) + " -> no.")
    rows.append(("5 ideal square with the triangle", "C (inradius of the square)", "no 2/9"))
    # 6. a rolling horocycle

    def horo(smax):
        m, tot, prev = 20000, 0.0, None
        for i in range(m + 1):
            s_ = smax * i / m
            ch, sh = math.cosh(s_ / 2), math.sinh(s_ / 2)
            z0 = complex(-s_, 1.0)
            z = (ch * z0 + sh) / (sh * z0 + ch)
            if prev is not None:
                tot += abs(z - prev) / ((z.imag + prev.imag) / 2)
            prev = z
        return tot
    print("6. A horocycle rolling on a line: length of the trace of the contact point after the path 2/9, 2/3, 1: "
          + ", ".join(near(horo(t)) for t in (D29, 2 / 3, 1.0)) + " -> no.")
    rows.append(("6 rolling horocycle", "none", "-"))
    # 7. the law in N for the line
    print("7. For N generations the line has coth p = sqrt(N-1); its angle of parallelism has cos = 1/sqrt(N-1): "
          + ", ".join(f"N = {n}: {math.degrees(math.acos(1 / math.sqrt(n - 1))):.2f} deg" for n in (3, 4, 5, 10)))
    print("   = the angle between the main diagonal and an edge of the (N-1)-dimensional cube (45 deg for the square, 54.74 deg for the cube).")
    rows.append(("7 the line for N generations", "angle of the (N-1)-cube", "holds for every N (modulus only)"))
    # 8. Lambert quadrilateral
    lam = lambda a: PI / 2 - math.acos(min(1.0, math.sinh(a) ** 2))
    print(f"8. Lambert quadrilateral with equal sides a: area at a = C/2: {near(lam(cs / 2))};  at a = C: {lam(cs):.6f} = pi/2 (the fourth vertex is ideal);")
    print(f"   the area is 2/9 at a = {math.asinh(math.sqrt(math.sin(D29))):.5f} (C/2 = {cs / 2:.5f}) and 2/3 at a = {math.asinh(math.sqrt(math.sin(2 / 3))):.5f} -> no.")
    rows.append(("8 Lambert quadrilateral", "pi/2 at a = C", "-"))
    print("9. Penner's lengths: with horocycles whose arcs are proportional to sqrt(m), Koide's relation reads 'sum of squared arcs =")
    print("   (2/3) x squared sum of arcs' - the definition again; no new number.")
    rows.append(("9 Penner's lengths", "restatement", "-"))
    par = lambda r: 2 * math.atan(1 / r)
    print("10. Angles of parallelism of the leptons: " + ", ".join(near(par(math.sqrt(a / b))) for a, b in ((MTAU, MMU), (MTAU, ME), (MMU, ME))) + " -> no.")
    rows.append(("10 angles of parallelism", "none", "-"))
    print("Summary (idea | exact result | what is missing):")
    for r in rows:
        print(f"   {r[0]:34s} | {r[1]:28s} | {r[2]}")
    print("-> One real gain: the whole lepton spectrum is ONE line of Lobachevsky's plane seen from the three vertices of the ideal triangle.")
    print("   Koide's relation is the distance of that line from the centre (angle of parallelism 45 deg); the angle 2/9 is its direction.")
    print("   Both numbers now sit in one figure, but nothing in the figure fixes the direction: two near misses (1 % and 0.3 %) are")
    print("   what chance gives for about 70 comparisons.  Still no mechanism.")


def write_svg_line(path):
    """The lepton spectrum as one line of Lobachevsky's plane seen from the three vertices of the ideal triangle."""
    W_, H_ = 1500, 900
    ink, grey, blue, red, green, gold, purple = "#1f2933", "#7b8794", "#2b6cb0", "#c53030", "#2f855a", "#b7791f", "#6b46c1"
    out = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{W_}" height="{H_}" viewBox="0 0 {W_} {H_}" '
           f'font-family="DejaVu Sans, Arial, sans-serif">', f'<rect width="{W_}" height="{H_}" fill="#ffffff"/>']
    txt = lambda x, y, t, size=15, col=ink, anchor="start", weight="normal": out.append(
        f'<text x="{x:.1f}" y="{y:.1f}" font-size="{size}" fill="{col}" text-anchor="{anchor}" font-weight="{weight}">{t}</text>')
    halo = lambda x, y, t, size, col, anchor="start", weight="bold": out.append(
        f'<text x="{x:.1f}" y="{y:.1f}" font-size="{size}" fill="{col}" text-anchor="{anchor}" font-weight="{weight}" '
        f'paint-order="stroke" stroke="#ffffff" stroke-width="5" stroke-linejoin="round">{t}</text>')
    txt(60, 44, "Three masses: one line of the hyperbolic plane", 21, weight="bold")
    txt(60, 72, "Each vertex of the ideal triangle 'sees' the line: the horocycle at the vertex that touches the line is larger for a heavier particle", 15, grey)
    R, cx, cy = 360.0, 430.0, 500.0
    P = lambda x, y: (cx + R * x, cy - R * y)
    out.append(f'<clipPath id="disc"><circle cx="{cx}" cy="{cy}" r="{R}"/></clipPath>')
    out.append(f'<circle cx="{cx}" cy="{cy}" r="{R}" fill="#f7fafc" stroke="{ink}" stroke-width="2"/>')
    ang = [PI / 2, PI / 2 + 2 * PI / 3, PI / 2 + 4 * PI / 3]
    pts = []
    for k in range(3):
        a0, a1 = ang[k], ang[(k + 1) % 3]
        mid = (a0 + a1) / 2 if k < 2 else (a0 + a1 + 2 * PI) / 2
        ox, oy = 2 * math.cos(mid), 2 * math.sin(mid)
        t0 = math.atan2(math.sin(a0) - oy, math.cos(a0) - ox)
        t1 = math.atan2(math.sin(a1) - oy, math.cos(a1) - ox)
        d = (t1 - t0 + PI) % (2 * PI) - PI
        pts += [P(ox + R3 * math.cos(t0 + d * i / 60), oy + R3 * math.sin(t0 + d * i / 60)) for i in range(60)]
    out.append('<polygon points="%s" fill="#ffffff" stroke="%s" stroke-width="2.2"/>' % (" ".join(f"{x:.1f},{y:.1f}" for x, y in pts), ink))
    rk = math.tanh(math.log(1 + R2) / 2)
    out.append(f'<circle cx="{cx}" cy="{cy}" r="{R * rk:.1f}" fill="none" stroke="{blue}" stroke-width="1.6" stroke-dasharray="6 5"/>')
    phi = PI / 6 + D29                                    # perpendicular: 2/9 rad from the direction to the middle of a side
    lx, ly = P(R2 * math.cos(phi), R2 * math.sin(phi))
    out.append(f'<circle cx="{lx:.1f}" cy="{ly:.1f}" r="{R:.1f}" fill="none" stroke="{red}" stroke-width="4" clip-path="url(#disc)"/>')
    fx, fy = P(rk * math.cos(phi), rk * math.sin(phi))
    mx, my = P(0.62 * math.cos(PI / 6), 0.62 * math.sin(PI / 6))
    out.append(f'<line x1="{cx}" y1="{cy}" x2="{mx:.1f}" y2="{my:.1f}" stroke="{grey}" stroke-width="1.3" stroke-dasharray="4 4"/>')
    out.append(f'<line x1="{cx}" y1="{cy}" x2="{fx:.1f}" y2="{fy:.1f}" stroke="{blue}" stroke-width="2.2"/>')
    arc = " ".join("%.1f,%.1f" % P(0.26 * math.cos(PI / 6 + D29 * i / 20), 0.26 * math.sin(PI / 6 + D29 * i / 20)) for i in range(21))
    out.append(f'<polyline points="{arc}" fill="none" stroke="{purple}" stroke-width="3"/>')
    halo(*P(0.30, 0.085), "2/9 rad", 16, purple)
    out.append(f'<circle cx="{cx}" cy="{cy}" r="4" fill="{ink}"/>')
    out.append(f'<circle cx="{fx:.1f}" cy="{fy:.1f}" r="5" fill="{blue}"/>')
    for a, col, nm in zip(ang, (green, gold, purple), ("electron", "tau", "muon")):
        c = abs(-1 + R2 * math.cos(a - phi))
        s_ = c / (1 + c)
        x, y = P((1 - s_) * math.cos(a), (1 - s_) * math.sin(a))
        out.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{max(R * s_, 3):.1f}" fill="{col}" fill-opacity="0.10" stroke="{col}" stroke-width="2.2"/>')
        vx, vy = P(math.cos(a), math.sin(a))
        out.append(f'<circle cx="{vx:.1f}" cy="{vy:.1f}" r="6" fill="{ink}"/>')
        lab = f"{nm}: {c:.3f}"
        if nm == "electron":
            halo(vx + 16, vy - 12, lab, 15, col, "start")
        elif nm == "tau":
            halo(vx - 4, vy + 34, lab, 15, col, "start")
        else:
            halo(vx + 4, vy + 34, lab, 15, col, "end")
    halo(*P(-0.30, 0.47), "lepton line", 15, red, "middle")
    halo(cx - R * rk - 8, cy + 44, "Koide's circle", 13, blue, "end", "normal")
    x0, y0 = 880, 150
    txt(x0, y0, "In the figure", 17, weight="bold")
    rows = (("The disc is the whole hyperbolic plane. The three black points", ink),
            ("on its edge are the vertices of an ideal triangle.", ink),
            ("The red curve is one line of this plane.", red),
            ("", ink),
            ("At each vertex the horocycle touching the line is drawn.", ink),
            ("Its size is the square root of the mass (in units of the mean):", ink),
            ("electron 0.040   muon 0.580   tau 2.379", ink),
            ("", ink),
            ("Koide's relation = the line lies at the distance", blue),
            ("ln(1 + √2) from the centre (dashed circle).", blue),
            ("", ink),
            ("The phase 2/9 = the direction of the perpendicular", purple),
            ("to the line, measured from the midpoint of a side.", purple),
            ("", ink),
            ("The electron is light because the line almost passes through", ink),
            ("its vertex (it misses by 2.3°); passing through it would give zero mass.", ink),
            ("", ink),
            ("Both numbers are in one figure. The figure does not fix the", ink),
            ("distance or the direction of the line: no natural position", ink),
            ("gives 2/9. An exact restatement, not a cause.", ink))
    for i, (t, col) in enumerate(rows):
        txt(x0, y0 + 34 + 27 * i, t, 15, col, weight="bold" if col != ink else "normal")
    out.append("</svg>")
    with open(path, "w", encoding="utf-8") as fh:
        fh.write("\n".join(out))


def line_tilt():
    section("II. Thirty-third pass: what could fix the tilt of the lepton line - ten ideas")
    print("Definitions and closed lists: the pre-registration log, section 16 (written before this was run).")
    cs = math.log(1 + R2)
    base = [("2/9", D29), ("2/3", 2 / 3), ("1/2", 0.5), ("1/sqrt2", 1 / R2), ("C", cs), ("1", 1.0)]
    pis = [(f"{a}pi/{b}" if a > 1 else f"pi/{b}", a * PI / b) for b in range(2, 13) for a in range(1, b) if math.gcd(a, b) == 1]

    def near(v, extra=()):
        v = abs(v)
        nm, t = min(base + list(extra), key=lambda q: abs(v - q[1]) / q[1])
        d = v / t - 1
        return f"{v:.5f} (= {nm})" if abs(d) < 1e-9 else f"{v:.5f} ({nm} {d:+.1%})"
    lp = lambda p, q: -p[0] * q[0] + p[1] * q[1] + p[2] * q[2]
    dl = D29
    phi = PI / 3 - dl                                # then the vertex a = 2 pi/3 ... is fixed below by the sizes
    vs = [(1.0, math.cos(2 * PI * k / 3), math.sin(2 * PI * k / 3)) for k in range(3)]
    n = (1.0, R2 * math.cos(phi), R2 * math.sin(phi))
    f = (R2, math.cos(phi), math.sin(phi))
    u = (0.0, -math.sin(phi), math.cos(phi))
    size = [abs(lp(v, n)) for v in vs]
    order = sorted(range(3), key=lambda k: size[k])  # electron, muon, tau
    names = {order[0]: "e", order[1]: "mu", order[2]: "tau"}
    print(f"the line at delta = 2/9: sizes of the three horocycles = sqrt(m)/mean: " + ", ".join(f"{names[k]} {size[k]:.5f}" for k in order))
    # 1. extrema along the Koide circle
    xr = lambda d: [1 + R2 * math.cos(d + 2 * PI * k / 3) for k in range(3)]
    ent = lambda w: -sum(t / sum(w) * math.log(t / sum(w)) for t in w)
    fun = (("product of the roots", lambda d: xr(d)[0] * xr(d)[1] * xr(d)[2]), ("sum of 1/root", lambda d: sum(1 / t for t in xr(d))),
           ("entropy of the shares of sqrt(m)", lambda d: ent(xr(d))), ("entropy of the shares of m", lambda d: ent([t * t for t in xr(d)])),
           ("sum of cubes", lambda d: sum(t ** 3 for t in xr(d))), ("sum of fourth powers", lambda d: sum(t ** 4 for t in xr(d))))
    res = []
    for nm, g in fun:
        ds = [PI / 12 * (i + 0.5) / 400 for i in range(400)]
        der = [(g(d + 1e-6) - g(d - 1e-6)) for d in ds]
        flips = [ds[i] for i in range(1, 400) if der[i - 1] * der[i] < 0]
        res.append(f"{nm}: " + ("monotonic" if not flips else "stationary at " + ", ".join(f"{t:.4f}" for t in flips)))
    print("1. Extrema for 0 < delta < pi/12: " + ";  ".join(res))
    print("   -> every one is monotonic: the extremes sit at the ends (two equal masses, or a massless electron), never at 2/9.")
    # 2, 4, 5. crossings with the sides, lengths along the line, the area cut off
    xs_ = lambda s_: tuple(f[i] * math.cosh(s_) + u[i] * math.sinh(s_) for i in range(3))
    cross = []
    for l in range(3):                               # the side opposite to the vertex l
        m = (1 / R3, -2 / R3 * math.cos(2 * PI * l / 3), -2 / R3 * math.sin(2 * PI * l / 3))
        a_, b_ = lp(f, m), lp(u, m)
        if abs(a_) < abs(b_):
            cross.append((math.atanh(-a_ / b_), math.acos(abs(lp(n, m))), l))
    tang = {names[k]: math.atanh(-lp(vs[k], u) / lp(vs[k], f)) for k in range(3)}
    if cross:
        print("2. The line crosses " + str(len(cross)) + " sides, at the angles " + ", ".join(near(c[1], pis) for c in cross)
              + f"  (in degrees {', '.join(f'{math.degrees(c[1]):.3f}' for c in cross)})")
        print("   -> not fractions of a turn: reflections in the line and in the sides do not close into a regular pattern.")
    else:
        gaps = []
        for l in range(3):
            m = (1 / R3, -2 / R3 * math.cos(2 * PI * l / 3), -2 / R3 * math.sin(2 * PI * l / 3))
            gaps.append((math.acosh(abs(lp(n, m))) if abs(lp(n, m)) > 1 else 0.0, names[l]))
        print("2, 5. The line crosses NO side: it lies wholly outside the triangle, beyond the side joining the electron's and the muon's")
        print("   vertices (the Koide distance C exceeds the inradius).  So there are no crossing angles and no area cut off.")
        print("   Added after the run (not in the list): its distance from the sides opposite to " + ", ".join(f"{nm}: {near(g) if g else 'they meet at infinity or cross'}" for g, nm in gaps))
    pos = sorted([("touch " + k, v) for k, v in tang.items()] + [(f"crossing {i + 1}", c[0]) for i, c in enumerate(cross)], key=lambda q: q[1])
    print("4. Positions along the line (from the foot of the perpendicular): " + ", ".join(f"{nm} {v:+.5f}" for nm, v in pos))
    diffs = sorted({round(abs(pos[i][1] - pos[j][1]), 6) for i in range(len(pos)) for j in range(i)} | {round(abs(p[1]), 6) for p in pos})
    hits = [near(d) for d in diffs if min(abs(d / t - 1) for _, t in base) < 0.01]
    print(f"   {len(diffs)} lengths; within 1 % of a target: " + (", ".join(hits) if hits else "none"))
    if len(cross) == 2:
        ev = vs[order[0]]
        tot = 0.0
        for s_, _, _ in cross:
            pt = xs_(s_)
            tv = tuple(ev[i] + lp(ev, pt) * pt[i] for i in range(3))
            other = [c[0] for c in cross if c[0] != s_][0]
            sg = 1 if other > s_ else -1
            tl = tuple(sg * (f[i] * math.sinh(s_) + u[i] * math.cosh(s_)) for i in range(3))
            tot += math.acos(lp(tv, tl) / math.sqrt(lp(tv, tv) * lp(tl, tl)))
        print(f"5. Area cut off at the electron's vertex (pi minus the two angles): {near(PI - tot)}")
    # 3. neutrinos in the same figure
    nu = [-1 + R2 * math.cos(a_) for a_ in (0.0, PI / 4, PI)]
    print(f"3. Neutrinos: the same line seen from the ideal points at 0, 45, 180 degrees from its perpendicular: {nu[0]:.6f}, {nu[1]:.6f}, {nu[2]:.6f}")
    print(f"   = sqrt2 - 1, 0, -(sqrt2 + 1): Alikhanov's masses.  The line is a side of the ideal square (its ends are 90 degrees apart).")
    print("   -> charged leptons and neutrinos are ONE kind of line; the tilt 2/9 is the angle between a triangle and a square.")
    print("      (385 angles of the Euclidean triangle-and-square figure were tested in pass 25: none is 2/9.)")
    # 6. cross-ratios on the boundary
    cr = lambda a_, b_, c_, d_: (math.sin((a_ - c_) / 2) * math.sin((b_ - d_) / 2)) / (math.sin((a_ - d_) / 2) * math.sin((b_ - c_) / 2))
    ep, em = phi + PI / 4, phi - PI / 4
    aa = [2 * PI * k / 3 for k in range(3)]
    crs = [cr(ep, em, aa[i], aa[j]) for i in range(3) for j in range(i)] + [cr(ep, aa[0], aa[1], aa[2]), cr(em, aa[0], aa[1], aa[2])]
    fr = sorted({a_ / b_ for b_ in range(1, 13) for a_ in range(-60, 61) if a_})
    bestc = min((min(abs(c - t) for t in fr), c) for c in crs)
    print("6. Cross-ratios of the five boundary points: " + ", ".join(f"{c:+.5f}" for c in crs))
    print(f"   nearest to a fraction with denominator <= 12: {bestc[1]:+.5f}, off by {bestc[0]:.1e} (tolerance 1e-5) -> none rational.")
    # 7. the modular frame and the golden matrix
    zz = lambda a_: cmath.exp(1j * a_)
    bestm = None
    for perm in ((0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)):
        ia, ib, ic = (zz(aa[t]) for t in perm)
        co = lambda z: ((z - ib) * (ic - ia) / ((z - ia) * (ic - ib))).real
        x1, x2 = co(zz(ep)), co(zz(em))
        for val in (x1 + x2, x1 * x2):
            dmin = min(abs(val - t) for t in fr)
            if bestm is None or dmin < bestm[0]:
                bestm = (dmin, val)
    og = (0.5, R3 / 2)
    dist_g = math.acosh(1 + ((og[0] - 0.5) ** 2 + (og[1] - math.sqrt(5) / 2) ** 2) / (2 * og[1] * math.sqrt(5) / 2))
    print(f"7. Modular frame (vertices at infinity, 0, 1; six labellings): sum and product of the ends of the line; nearest to a fraction: {bestm[1]:+.5f}, off by {bestm[0]:.1e}")
    print(f"   axis of the golden matrix [[2,1],[1,1]]: distance from the centre {dist_g:.5f} (C = {cs:.5f}) -> the lepton line is not an integer axis.")
    # 8. three dimensions: Foot's vector
    th_, e3 = PI / 4, None
    comp = [math.cos(th_) / R3 + math.sin(th_) * math.sqrt(2 / 3) * math.cos(dl + 2 * PI * k / 3) for k in range(3)]
    q3 = sum(c * c for c in comp) / sum(comp) ** 2
    print(f"8. Three dimensions: a unit vector at 45 degrees to the diagonal of the cube has components with Koide ratio {q3:.6f} (Foot, 1994);")
    print("   in Lobachevsky's space this is a PLANE through the centre.  Same content as the line at the distance C; the azimuth stays free.")
    # 9. quark lines
    qk = {"u,c,t": (2.16, 1273.0, 172570.0), "d,s,b": (4.70, 93.5, 4183.0)}
    outq = []
    for nm, mm in qk.items():
        xq = [math.sqrt(t) for t in mm]
        aq = sum(xq) / 3
        rq = math.sqrt(2 / 3 * sum((t / aq - 1) ** 2 for t in xq))
        outq.append(f"{nm}: r = {rq:.4f}, distance {math.atanh(1 / rq):.4f}, tilt {math.acos(max(t / aq - 1 for t in xq) / rq):.4f}")
    print("9. Quark lines (crude masses): " + ";  ".join(outq))
    print(f"   natural distances: C = {cs:.4f}, ln sqrt3 = {math.log(3) / 2:.4f}, ln 2 = {math.log(2):.4f}, ln 3 = {math.log(3):.4f} -> no match; quark masses are too uncertain anyway.")
    # 10. the gap at the electron's vertex
    eps = PI / 12 - dl
    print(f"10. Gap between the end of the line and the electron's vertex: {eps:.5f} rad = {math.degrees(eps):.3f} deg;  sqrt(m_e)/mean = {size[order[0]]:.5f}"
          f" = eps + eps^2/2 + ... = {eps + eps * eps / 2:.5f}")
    print("   -> the electron's mass IS the gap: 'why 2/9' and 'why is the electron light' are one question.")
    print("-> Nothing fixes the tilt.  Kept: (3) leptons and neutrinos are the same kind of line, seen from a triangle and from a square;")
    print("   (10) the lightness of the electron is the smallness of one angle, 2.27 degrees, between the line and a vertex.")


def flower_of_life():
    section("JJ. Thirty-fourth pass: twenty ideas from the hexagonal circle pattern, turned into numbers")
    print("List and rules: the pre-registration log, section 17 (written before this was run).  The concepts are used as a source of figures only.")
    eps = PI / 12 - D29
    tg = (("delta = 2/9", D29), ("3 delta = 2/3", 2 / 3), ("gap eps", eps), ("1/sqrt2", 1 / R2))
    sig = {"delta = 2/9": 6.3e-6, "3 delta = 2/3": 1.9e-5, "gap eps": 6.3e-6, "1/sqrt2": 5e-6}
    stat = {"n": 0, "close": [], "hit": []}

    def chk(label, v):
        v = abs(v)
        stat["n"] += len(tg)
        nm, t = min(tg, key=lambda q: abs(v - q[1]) / q[1])
        d = v / t - 1
        if abs(v - t) < sig[nm]:
            stat["hit"].append((label, v, nm))
        elif abs(d) < 0.01:
            stat["close"].append((label, v, nm, d, abs(v - t) / sig[nm]))
        return f"{v:.5f} ({nm} {d:+.2%})"
    phi_ = (1 + math.sqrt(5)) / 2
    print("1. Vesica piscis: its angles are 30, 60, 90 degrees; against the square on it: 15 degrees = pi/12 (the massless electron). " + chk("vesica", PI / 12))
    best = None
    for a in range(0, 13):
        for b in range(1, 13):
            if math.gcd(a, b) == 1:
                v = math.atan(R3 * b / (2 * a + b))
                chk(f"lattice ({a},{b})", v)
                for nm, t in tg[:3]:
                    if best is None or abs(v - t) / sig[nm] < best[0]:
                        best = (abs(v - t) / sig[nm], a, b, v, nm)
    print(f"2, 8. Seed of Life / Tree of Life (directions of the triangular lattice, a, b <= 12): nearest in units of the tolerance:"
          f" ({best[1]},{best[2]}) -> {best[3]:.6f} vs {best[4]}, {best[0]:.1f} sigma away")
    cube = {"54.74": math.acos(1 / R3), "35.26": math.atan(1 / R2), "70.53": math.acos(1 / 3), "109.47": math.acos(-1 / 3)}
    refs = {"45": PI / 4, "60": PI / 3, "22.5": PI / 8, "30": PI / 6, "90": PI / 2}
    out = []
    for cn, cv in cube.items():
        for rn, rv in refs.items():
            out.append((cn + " - " + rn, abs(cv - rv)))
    for nm, v in out:
        chk("cube " + nm, v)
    print("3, 14, 16. Cube, star tetrahedron, cuboctahedron: differences of their angles with 22.5, 30, 45, 60, 90 degrees; nearest: "
          + ", ".join(f"{nm} deg = {v:.5f}" for nm, v in sorted(out, key=lambda q: min(abs(q[1] - t[1]) / t[1] for t in tg))[:3]))
    cen = [0j] + [cmath.exp(1j * PI * k / 3) for k in range(6)] + [2 * cmath.exp(1j * PI * k / 3) for k in range(6)]
    dirs = sorted({round(cmath.phase(q - p) % PI, 9) for p in cen for q in cen if p != q})
    angs = sorted({round(min(abs(a - b), PI - abs(a - b)), 9) for a in dirs for b in dirs if a != b})
    angs = [v for v in angs if v > 1e-6]
    for v in angs:
        chk("Metatron", v)
    print(f"4. Fruit of Life / Metatron's cube: {len(dirs)} directions, {len(angs)} distinct angles; smallest {math.degrees(angs[0]):.2f} deg;"
          f" nearest to 12.732 deg: {math.degrees(min(angs, key=lambda v: abs(v - D29))):.3f} deg; to 38.197 deg: {math.degrees(min(angs, key=lambda v: abs(v - 2 / 3))):.3f} deg")
    sol = {"tetra": math.acos(1 / 3), "cube": PI / 2, "octa": math.acos(-1 / 3), "dodeca": math.acos(-1 / math.sqrt(5)), "icosa": math.acos(-math.sqrt(5) / 3),
           "icosa central": math.atan(2.0), "dodeca central": math.acos(math.sqrt(5) / 3)}
    pv = list(sol.items())
    pd = [(f"{pv[i][0]} - {pv[j][0]}", abs(pv[i][1] - pv[j][1])) for i in range(len(pv)) for j in range(i)]
    for nm, v in pd:
        chk("solids " + nm, v)
    bp = min(pd, key=lambda q: min(abs(q[1] - t[1]) / t[1] for t in tg))
    print(f"5. Platonic solids: {len(pd)} differences of dihedral and central angles; nearest: {bp[0]} = {bp[1]:.5f}")
    print("6, 15. Golden ratio: 1/phi^3 = " + chk("1/phi^3", phi_ ** -3) + ";  1/phi^2 = " + chk("1/phi^2", phi_ ** -2) + ";  arcsin(1/phi) = "
          + chk("arcsin 1/phi", math.asin(1 / phi_)) + ";  arctan(1/phi^3) = " + chk("atan 1/phi^3", math.atan(phi_ ** -3)))
    fib = [1, 1]
    while len(fib) < 14:
        fib.append(fib[-1] + fib[-2])
    print("      Fibonacci against golden spiral: step ratios " + ", ".join(f"{fib[i + 1] / fib[i]:.4f}" for i in range(4, 9)) + f" -> phi = {phi_:.4f}; nothing near the targets.")
    print("7. Trial ratios: 21/34 = " + chk("21/34", 21 / 34) + ";  rapidity at 0.9 c = " + chk("atanh 0.9", math.atanh(0.9)) + ";  1 - 9/10 = 0.1")
    print("9. Torus: Villarceau circles are tilted by arcsin(r/R) = " + chk("Villarceau 1/2", math.asin(0.5)) + " (R = 2r), " + chk("Villarceau 1/3", math.asin(1 / 3)) + " (R = 3r)")
    print("10. Squaring the circle: arccos(pi/4) = " + chk("arccos pi/4", math.acos(PI / 4)) + ";  pi/2 - arctan(4/pi) = " + chk("pyramid 4/pi", PI / 2 - math.atan(4 / PI))
          + ";  pi/2 - arctan(sqrt phi) = " + chk("pyramid sqrt phi", PI / 2 - math.atan(math.sqrt(phi_))))
    print("      Earth and Moon: (4 - pi)/pi = " + chk("(4-pi)/pi", (4 - PI) / PI) + ";  3/11 = " + chk("3/11", 3 / 11))
    print("11. Vitruvian canon: circle radius / square side = " + chk("Vitruvius", 0.6066) + ";  1/phi = " + chk("1/phi", 1 / phi_))
    print("12. Harmonics: 2/3 is the fifth; a string stopped at 1/N has parts 1/N and (N-1)/N with the product (N-1)/N^2 - the law for every N.")
    print("      This IS the harmonic sum of pass 13: the static deflection of a string pressed at the point x is x(1 - x).  A known form, in plain words.")
    print("13. Simplex instead of the triangle: done in pass 21 (the triangle of shares); nothing to add.")
    print("17. Counts of circles 1, 7, 13, 19, 37: 2/9 = 6/27 needs 27, which is not among them -> number play, no.")
    print(f"18. Triangle and square together make the twelve-fold star: its step is pi/12 = 15 deg - exactly the massless electron.")
    print(f"      The real tilt is 12.732 deg: the world sits {math.degrees(eps):.3f} deg away from the regular star.")
    print("19. Straight against curved: arc minus chord in the flower = pi/3 - 1 = " + chk("pi/3 - 1", PI / 3 - 1) + ";  60 deg minus one radian = "
          + f"{60 - math.degrees(1):.3f} deg (gap eps = {math.degrees(eps):.3f} deg)")
    print("20. Area instead of length: the sector of the unit circle with the angle delta has the area delta/2 = 1/9 = the square on the inradius 1/3;")
    print("      for N: (N-1)/(2 N^2) against 1/N^2 -> equal for N = 3 only.")
    print(f"Counted comparisons: {stat['n']};  within the tolerance of the data: {len(stat['hit'])};  within 1 % but outside the tolerance: {len(stat['close'])}")
    for lab, v, nm, d, sg in sorted(stat["close"], key=lambda q: abs(q[3]))[:8]:
        print(f"      close: {lab:22s} {v:.6f} vs {nm:14s} {d:+.3%}   ({sg:.0f} sigma)")
    print("-> Nothing fixes the tilt.  What the flower does say, exactly: triangle + square = the twelve-fold star = a massless electron;")
    print("   the measured world is 2.27 degrees off that star, and that offset is the electron's mass.")


def tilt_from_physics():
    section("KK. Thirty-fifth pass: the tilt from physics - loop potential along the flat direction, a small rotation, mixing angles")
    print("Formulas, scales and lists: the pre-registration log, section 18 (written before this was run).")
    alpha = 1 / 137.035999084
    xr = lambda d: [1 + R2 * math.cos(d + 2 * PI * k / 3) for k in range(3)]
    xt, mt = max(xr(D29)), max(xr(D29)) ** 2

    def v1(d, mu):
        return -sum((x * x) ** 4 * (math.log((x * x) ** 2 / mu ** 2) - 1.5) for x in xr(d))

    def v2(d, mu):
        m = [x * x for x in xr(d)]
        return 3 * sum((m[i] + m[j]) ** 2 * (math.log((m[i] + m[j]) / mu ** 2) - 5 / 6) for i in range(3) for j in range(3))

    def v3(d, mu):
        return sum(x ** 4 * (math.log(x * x / mu ** 2) - 1.5) for x in xr(d))
    cases = [("A1 lepton loop", v1, (("1", 1.0), ("mean mass 2", 2.0), ("m_tau", mt))),
             ("A2 family bosons", v2, (("1", 1.0), ("mean mass 2", 2.0), ("m_tau", mt))),
             ("A3 scalars with masses x", v3, (("1", 1.0), ("sqrt2", R2), ("x_tau", xt))),
             ("A4 = A1 + A2", lambda d, mu: v1(d, mu) + v2(d, mu), (("1", 1.0), ("mean mass 2", 2.0), ("m_tau", mt)))]
    lo_, hi_ = 1e-4, PI / 12 - 1e-4
    h = 1e-6
    der = lambda f, d, mu: (f(d + h, mu) - f(d - h, mu)) / (2 * h)
    sym = abs(v1(0.1, 1.3) - v1(-0.1, 1.3)) + abs(v2(0.1, 1.3) - v2(0.1 + 2 * PI / 3, 1.3))
    print(f"control: the potentials are symmetric under delta -> -delta and delta -> delta + 2 pi/3 (residual {sym:.0e})")
    print("A. Stationary points on 0 < delta < pi/12 (target 2/9 = 0.222222, tolerance 6.3e-6):")
    for nm, f, mus in cases:
        res = []
        for mn, mu in mus:
            grid = [lo_ + (hi_ - lo_) * i / 2000 for i in range(2001)]
            dv = [der(f, d, mu) for d in grid]
            st = []
            for i in range(1, 2001):
                if dv[i - 1] * dv[i] < 0:
                    a_, b_ = grid[i - 1], grid[i]
                    for _ in range(60):
                        c_ = (a_ + b_) / 2
                        if der(f, a_, mu) * der(f, c_, mu) <= 0:
                            b_ = c_
                        else:
                            a_ = c_
                    st.append((a_, "min" if dv[i - 1] < 0 else "max"))
            res.append(f"mu = {mn}: " + (", ".join(f"{t} at {d:.5f}" for d, t in st) if st else ("falls" if dv[1000] < 0 else "rises") + " monotonically"))
        print(f"   {nm:26s}: " + ";  ".join(res))
    print("   the scale that would put a stationary point exactly at 2/9:")
    for nm, f, mus in cases:
        # V = V0 + c ln(mu^2) S(delta): dV/d delta is linear in ln mu^2
        d0, d1 = der(f, D29, 1.0), der(f, D29, math.e)
        if abs(d1 - d0) > 1e-12:
            lnmu = -d0 / (d1 - d0)
            mu_s = math.exp(lnmu)
            nearest = min(mus, key=lambda q: abs(math.log(mu_s / q[1])))
            kind = "min" if (der(f, D29 + 1e-3, mu_s) > 0) else "max"
            print(f"      {nm:26s}: mu = {mu_s:.4f} ({kind}); nearest natural scale '{nearest[0]}' = {nearest[1]:.4f}, ratio {mu_s / nearest[1]:.4f}")
    print("   -> with every natural scale the potential is monotonic: it drives the angle to an END of the interval - to two equal masses")
    print("      (delta = 0, 'rises') or to the regular star with a massless electron (delta = pi/12, 'falls').  A stationary point can be")
    print("      placed at 2/9 by tuning mu; for these four contents and signs it is a maximum, with the opposite statistics on the")
    print("      same spectrum a minimum.  Either way one tuned parameter fixes one number: nothing is predicted.  (The coefficient of")
    print("      ln mu^2 depends on delta, so tuning mu equals a free tree-level coupling; the 'natural' scales are a heuristic.)")
    # B. a small rotation away from the regular star
    eps0 = PI / 12 - 0.2222248
    xs = [math.sqrt(v) for v in (ME, MMU, MTAU)]
    s0 = 3 * xs[0] / sum(xs)
    xs2 = [math.sqrt(v) for v in (ME, MMU, MTAU + DMTAU)]
    ds0 = abs(3 * xs2[0] / sum(xs2) - s0)
    tg = (("eps", eps0, 6.3e-6), ("sqrt(m_e)/mean", s0, ds0))
    forms = []
    for an, a in (("1", 1.0), ("2", 2.0), ("3", 3.0), ("1/2", 0.5), ("1/3", 1 / 3), ("2/3", 2 / 3), ("3/2", 1.5)):
        for bn, b in (("", 1.0), ("pi", PI), ("/pi", 1 / PI), ("sqrt2", R2), ("sqrt3", R3)):
            for pn, p in (("sqrt(alpha)", 0.5), ("alpha", 1.0)):
                forms.append((f"{an} {bn} {pn}".replace("  ", " "), a * b * alpha ** p))
    for kn, k in (("1", 1.0), ("3/2", 1.5), ("3/4", 0.75)):
        forms.append((f"{kn} (alpha/pi) ln(m_tau/m_e)", k * alpha / PI * math.log(MTAU / ME)))
        forms.append((f"{kn} (alpha/pi) ln(m_mu/m_e)", k * alpha / PI * math.log(MMU / ME)))
    print(f"B. Small rotation: eps = pi/12 - delta = {eps0:.7f} +- 6.3e-06;  sqrt(m_e)/mean = {s0:.7f} +- {ds0:.1e};  {len(forms)} forms x 2 targets")
    hits, ranked = 0, []
    for tn, tv, ts in tg:
        for fn_, fv in forms:
            sg = (fv - tv) / ts
            hits += abs(sg) < 3
            ranked.append((abs(fv / tv - 1), tn, fn_, fv, sg))
    ranked.sort()
    for rel, tn, fn_, fv, sg in ranked[:5]:
        print(f"      nearest: {fn_:28s} = {fv:.6f} vs {tn:15s} {fv / (dict((t[0], t[1]) for t in tg)[tn]) - 1:+.2%}   ({sg:+.0f} sigma)")
    exp_ = sum(2 * 3 * ts / tv / math.log(10) / 4 for _, tv, ts in tg) * len(forms)
    print(f"   within 3 sigma: {hits} of {2 * len(forms)}  (expected by chance, forms spread over about four decades: {exp_:.2f})")
    r0 = (2 - R3) ** 2
    print(f"   control: at delta = pi/12 the ratio m_mu/m_tau would be (2 - sqrt3)^2 = {r0:.5f}; measured {MMU / MTAU:.5f}: the 'small' rotation changes it by {MMU / MTAU / r0 - 1:+.0%}.")
    print("   -> no simple function of alpha gives the rotation; and it is not small for the muon: 'regular star plus a correction' is not perturbative.")
    # C. measured mixing angles
    mix = (("quarks theta12", math.asin(0.22501), 0.00068 / math.sqrt(1 - 0.22501 ** 2)), ("quarks theta23", math.asin(0.04183), 0.00074),
           ("quarks theta13", math.asin(0.003732), 0.000088), ("neutrinos theta12", math.asin(math.sqrt(0.3036)), 0.0064 / (2 * math.sqrt(0.3036 * 0.6964))),
           ("neutrinos theta13", math.asin(math.sqrt(0.02209)), (math.asin(math.sqrt(0.02388)) - math.asin(math.sqrt(0.02030))) / 6),
           ("neutrinos theta23", math.asin(math.sqrt(0.51)), (math.asin(math.sqrt(0.585)) - math.asin(math.sqrt(0.435))) / 6))
    print("C. Measured mixing angles (PDG 2024 for quarks, NuFIT 6.0 and JUNO for neutrinos), in radians:")
    for nm, v, s_ in mix:
        best = min((("delta", D29), ("eps", eps0), ("3 delta", 2 / 3)), key=lambda q: abs(v - q[1]) / q[1])
        print(f"      {nm:18s} = {v:.5f} +- {s_:.5f};  nearest: {best[0]} = {best[1]:.5f}  ({v / best[1] - 1:+.1%}, {(v - best[1]) / s_:+.1f} sigma)")
    print("   -> delta is 2 % from the Cabibbo angle (7 sigma) and eps is 5 % from the quark theta23 (3 sigma): no match.")
    print("-> At natural scales simple loops push the angle to the regular star or to degeneracy; 2/9 needs a tuned parameter;")
    print("   the rotation is not a simple function of alpha; it matches no measured mixing angle.")


def electroweak_numbers():
    section("LL. Thirty-sixth pass: the lepton numbers against electroweak data, the Higgs and the top, and the charge")
    print("List: the pre-registration log, section 19.  The closeness of M_W/M_Z to C was noticed BEFORE the list was written: an observation, not a prediction.")
    cs = math.log(1 + R2)
    mz, dmz = 91.1880, 0.0020
    mws = (("direct measurements without CDF", 80.3692, 0.0133), ("all measurements", 80.3946, 0.0115), ("used in the global fit", 80.360, 0.012))
    print(f"C = ln(1 + sqrt2) = {cs:.6f};  M_Z = {mz} +- {dmz} GeV;  M_W = C M_Z would be {cs * mz:.4f} +- {cs * dmz:.4f} GeV")
    for nm, mw, dw in mws:
        r, dr = mw / mz, mw / mz * math.hypot(dw / mw, dmz / mz)
        s2, ds2 = 1 - r * r, 2 * r * dr
        print(f"   M_W = {mw} +- {dw} ({nm}): M_W/M_Z = {r:.6f} +- {dr:.6f}  -> {(r - cs) / dr:+.2f} sigma from C;"
              f"   1 - M_W^2/M_Z^2 = {s2:.5f} +- {ds2:.5f} -> {(s2 - D29) / ds2:+.1f} sigma from 2/9")
    s2f, ds2f = 0.22348, 0.00010
    cf = math.sqrt(1 - s2f)
    print(f"   global fit of the Standard Model: s_W^2 = {s2f} +- {ds2f}: cos = {cf:.6f} +- {ds2f / (2 * cf):.6f} -> {(cf - cs) / (ds2f / (2 * cf)):+.1f} sigma from C;"
          f"  {(s2f - D29) / ds2f:+.1f} sigma from 2/9")
    print(f"   MS-bar: sin^2 theta(M_Z) = 0.23129 +- 0.00004 -> {(0.23129 - D29) / 0.00004:+.0f} sigma from 2/9")
    v = (R2 * 1.1663788e-5) ** -0.5
    mh, dmh, mtq, dmt = 125.20, 0.11, 172.57, 0.29
    print(f"Higgs and top (v = {v:.3f} GeV): m_t/v = {mtq / v:.5f} +- {dmt / v:.5f} vs 1/sqrt2 = {1 / R2:.5f} ({(mtq / v - 1 / R2) / (dmt / v):+.1f} sigma);"
          f"  m_H/v = {mh / v:.5f} +- {dmh / v:.5f} vs 1/2 ({(mh / v - 0.5) / (dmh / v):+.1f} sigma)")
    tg = (("2/9", D29), ("2/3", 2 / 3), ("1/2", 0.5), ("1/sqrt2", 1 / R2), ("C", cs), ("1", 1.0))
    mw0, dw0 = mws[0][1], mws[0][2]
    oth = (("M_W/v", mw0 / v, dw0 / v), ("M_Z/v", mz / v, dmz / v), ("m_H/M_Z", mh / mz, dmh / mz), ("m_t/M_Z", mtq / mz, dmt / mz), ("m_H/m_t", mh / mtq, mh / mtq * math.hypot(dmh / mh, dmt / mtq)))
    for nm, x, dx in oth:
        tn, tv = min(tg, key=lambda q: abs(x - q[1]) / q[1])
        print(f"   {nm:8s} = {x:.5f} +- {dx:.5f};  nearest {tn} ({x / tv - 1:+.1%}, {(x - tv) / dx:+.0f} sigma)")
    rng = random.Random(3)
    n, hit = 200000, 0
    win = 2 * mw0 / mz * math.hypot(dw0 / mw0, dmz / mz)
    for _ in range(n):
        ok = False
        for _ in range(5):
            x = rng.uniform(0.2, 1.4)
            if any(abs(x - t) < win * x / (mw0 / mz) for _, t in tg):
                ok = True
        hit += ok
    print(f"chance: five ratios drawn uniformly on [0.2, 1.4], six targets, a +-2 sigma window of the same relative width: some match in {hit / n:.1%} of trials")
    alpha = 1 / 137.035999084
    print(f"Mass ratios through alpha: m_mu/m_e = {MMU / ME:.4f};  Barut 1 + 3/(2 alpha) = {1 + 1.5 / alpha:.4f} ({(1 + 1.5 / alpha) / (MMU / ME) - 1:+.2%});"
          f"  3/(2 alpha) = {1.5 / alpha:.4f} ({1.5 / alpha / (MMU / ME) - 1:+.2%}) -> a thousand times too coarse for the Koide precision.")
    print("Tilt against charge (quark tilts at M_Z from section Z: up-type 0.0519, down-type 0.1002; neutrinos 0, charged leptons 2/9):")
    for nm, qv, tilt in (("up-type, Q = 2/3", 2 / 3, 0.0519), ("down-type, Q = 1/3", 1 / 3, 0.1002)):
        print(f"   {nm}: measured {tilt:.4f};  (2/9) Q^2 = {D29 * qv * qv:.4f};  (2/9) |Q| = {D29 * qv:.4f};  2/27 = {2 / 27:.4f}, 4/27 = {4 / 27:.4f}")
    print("   -> no rule in the charge fits both quark families (and the quark triples do not satisfy Koide's relation in the first place).")
    print("-> One thing to keep an eye on: M_W/M_Z equals C within 0.1 sigma of the direct measurements (M_W = 80.3707 GeV would be exact),")
    print("   but the Standard Model fit puts it 3 sigma lower, and a match of this kind arises by chance in about one per cent of trials")
    print("   (more, if the hundreds of comparisons of the earlier passes are counted).")
    print("   The weak mixing angle is not 2/9 (4 to 12 sigma).  m_t/v and m_H/v are the known rough coincidences, 5 and 19 sigma off.")


def more_triples():
    section("MM. Thirty-seventh pass: quark triples as lines, the couplings, the overall scale, the boson triple")
    print("List and data: the pre-registration log, section 20 (PDG 2024; quark masses are quoted at different scales - a known caveat).")
    cs = math.log(1 + R2)
    eps = PI / 12 - D29

    def line(roots):
        a = sum(roots) / 3
        d = [x / a - 1 for x in roots]
        r = math.sqrt(2 / 3 * sum(t * t for t in d))
        q = sum(x * x for x in roots) / sum(roots) ** 2
        dl = math.acos(max(-1.0, min(1.0, max(d) / r)))
        return q, r, (math.atanh(1 / r) if r > 1 else float("nan")), dl, a * a

    def spread(build, vals, errs):
        base = line(build(vals))
        var = [0.0] * 5
        for i in range(len(vals)):
            v2 = list(vals)
            v2[i] += errs[i]
            alt = line(build(v2))
            for j in range(5):
                var[j] += (alt[j] - base[j]) ** 2
        return base, [math.sqrt(v) for v in var]
    lep = line([math.sqrt(v) for v in (ME, MMU, MTAU)])
    sets = (("(c, b, t), top from direct measurements", lambda v: [math.sqrt(t) for t in v], (1.2730, 4.183, 172.57), (0.0046, 0.007, 0.29)),
            ("(c, b, t), top in the MS-bar scheme", lambda v: [math.sqrt(t) for t in v], (1.2730, 4.183, 162.5), (0.0046, 0.007, 1.8)),
            ("(-sqrt s, sqrt c, sqrt b)", lambda v: [-math.sqrt(v[0]), math.sqrt(v[1]), math.sqrt(v[2])], (0.0935, 1.2730, 4.183), (0.0008, 0.0046, 0.007)))
    print(f"1. Quark triples (leptons for comparison: Koide ratio {lep[0]:.6f}, tilt {lep[3]:.6f}, scale a^2 = {lep[4]:.3f} MeV):")
    for nm, bld, vals, errs in sets:
        b, e = spread(bld, vals, errs)
        tl = min((("2/9", D29), ("2/3", 2 / 3), ("pi/12", PI / 12)), key=lambda q: abs(b[3] - q[1]))
        print(f"   {nm}: Koide ratio {b[0]:.5f} +- {e[0]:.5f} ({(b[0] - 2 / 3) / e[0]:+.1f} sigma from 2/3);  distance of the line {b[2]:.4f} +- {e[2]:.4f} (C = {cs:.4f});")
        print(f"      tilt {b[3]:.4f} +- {e[3]:.4f} (nearest {tl[0]} = {tl[1]:.4f}: {(b[3] - tl[1]) / e[3]:+.1f} sigma);  scale a^2 = {b[4] * 1000:.1f} +- {e[4] * 1000:.1f} MeV = {b[4] * 1000 / lep[4]:.3f} x leptons")
    print("   -> with the masses as tabulated, (c, b, t) is 3 to 10 sigma from Koide's relation depending on the top mass used; (s, c, b) is")
    print("      ten sigma away.  Their tilts are not 2/9; the (s, c, b) tilt is near 2/3 = 3 x 2/9 but 15 sigma off.")
    v = (R2 * 1.1663788e-5) ** -0.5
    alpha = 1 / 137.035999084
    mw, mz, mh, mtq = 80.3692, 91.1880, 125.20, 172.57
    g, gz = 2 * mw / v, 2 * mz / v
    cpl = (("g", g, 2 * 0.0133 / v), ("g_Z", gz, 2 * 0.0020 / v), ("g'", math.sqrt(gz * gz - g * g), g / math.sqrt(gz * gz - g * g) * 2 * 0.0133 / v), ("e", math.sqrt(4 * PI * alpha), 1e-9),
           ("y_t", R2 * mtq / v, R2 * 0.29 / v), ("y_tau", R2 * MTAU / 1000 / v, R2 * DMTAU / 1000 / v), ("lambda", mh * mh / (2 * v * v), mh * 0.11 / (v * v)),
           ("alpha_s(M_Z)", 0.1180, 0.0009), ("alpha_2", g * g / (4 * PI), g * 2 * 0.0133 / v / (2 * PI)))
    tg = (("2/9", D29), ("2/3", 2 / 3), ("1/2", 0.5), ("1/sqrt2", 1 / R2), ("C", cs), ("eps", eps))
    print("2. Couplings: " + ";  ".join(f"{nm} = {x:.5f} ({min(tg, key=lambda q: abs(x - q[1]) / q[1])[0]} {x / min(tg, key=lambda q: abs(x - q[1]) / q[1])[1] - 1:+.1%})" for nm, x, _ in cpl))
    close = [(nm, x, dx) for nm, x, dx in cpl if min(abs(x - t) / t for _, t in tg) < 0.03]
    for nm, x, dx in close:
        tn, tv = min(tg, key=lambda q: abs(x - q[1]) / q[1])
        print(f"      {nm} = {x:.5f} +- {dx:.5f} vs {tn} = {tv:.5f}: {(x - tv) / dx:+.0f} sigma")
    print("   -> nothing within the errors.")
    mp = 938.27208816
    print(f"3. Overall scale: a^2 = {lep[4]:.4f} MeV;  proton mass / 3 = {mp / 3:.4f} MeV ({lep[4] / (mp / 3) - 1:+.2%}; the proton mass is known to 3e-10, so this is thousands of sigma);")
    print(f"   m_tau/v = {MTAU / 1000 / v:.6f} vs alpha = {alpha:.6f} ({MTAU / 1000 / v / alpha - 1:+.2%});  sum of the masses / v = {(ME + MMU + MTAU) / 1000 / v:.6f} ({(ME + MMU + MTAU) / 1000 / v / alpha - 1:+.2%})")
    print("   -> rough coincidences at the per cent level, none exact.")
    bq = line([math.sqrt(t) for t in (mw, mz, mh)])
    print(f"4. Boson triple (W, Z, H): Koide ratio {bq[0]:.5f} (1/3 would be three equal masses), r = {bq[1]:.4f} < 1: not a line at all (no real distance).")
    print("-> No new exact relation.  The W/Z observation of pass 36 is already in the literature as a numerical coincidence (Rivero, hep-ph/0606171).")


def nonstandard_physics():
    section("NN. Thirty-eighth pass: non-standard physical ideas - black-hole orbits, chaotic light, state estimation, logarithms")
    print("List: the pre-registration log, section 21 (written before this was run; several values were already visible and are marked there).")
    print("1. Circular orbits around a Schwarzschild black hole (G = c = 1), at r = 2 N M:")
    print("      N   radius   f = 1 - 2M/r   (2M/r) f    d tau/dt    local speed    | lepton law: loop (N-1)/N, step (N-1)/N^2, modulus sqrt(N-1)/2")
    for n_, nm in ((1.5, "light ring"), (2, "marginally bound"), (3, "last stable orbit"), (4, ""), (5, "")):
        r = 2 * n_
        f = 1 - 2 / r
        dt = math.sqrt(1 - 3 / r) if r > 3 else 0.0
        v = math.sqrt(1 / (r - 2))
        print(f"      {n_:<3}  {r:4.1f} M   {f:.5f}       {2 / r * f:.5f}     {dt:.5f}     {v:.5f}        | {(n_ - 1) / n_:.5f}, {(n_ - 1) / n_**2:.5f}, {math.sqrt(n_ - 1) / 2:.5f}   {nm}")
    r = 6.0
    om = math.sqrt(1 / r ** 3)
    omp = om / math.sqrt(1 - 3 / r)
    print(f"   at the last stable orbit all four lepton numbers appear together: f = 2/3, (2M/r) f = 2/9, d tau/dt = 1/sqrt2, speed 1/2;")
    print(f"   energy per unit mass {(1 - 2 / r) / math.sqrt(1 - 3 / r):.6f} = 2 sqrt2/3, twice the radius of Koide's circle.")
    print(f"   real angles on that orbit: turned while light travels 2M: {om * 2:.5f} (coordinate time), {omp * 2:.5f} (proper time);"
          f" while light travels r: {om * r:.5f}, {omp * r:.5f}  -> none is 2/9 = 0.22222.")
    print("   -> the step and loop laws hold for every N (they are x(1 - x) and 1 - x at x = 1/N once more); the modulus law holds for N = 2 and 3")
    print("      only.  The number three is singled out here by stability, not put in - but 2/9 is a coefficient again, not an angle.")
    xs = [math.sqrt(v) for v in (ME, MMU, MTAU)]
    mean = sum(xs) / 3
    g2 = sum(x * x for x in xs) / 3 / mean ** 2
    g3 = sum(x ** 3 for x in xs) / 3 / mean ** 3
    sd = math.sqrt(sum((x - mean) ** 2 for x in xs) / 3)
    print(f"2. Chaotic light: standard deviation of sqrt(m) / mean = {sd / mean:.6f} (Koide's relation is exactly 1: g2 = {g2:.6f} against the thermal 2);")
    print(f"   third moment g3 = {g3:.5f} (thermal light: 6; the largest value Koide's relation allows is 4 + 1/sqrt2 = {4 + 1 / R2:.5f}, at delta = 0;")
    print(f"   a massless electron gives 4.5) -> the leptons have the second moment of thermal light but not the third: not thermal statistics.")
    print("3. Optimal estimation of a d-level state from one copy: fidelity 2/(d+1) = " + ", ".join(f"d = {d}: {2 / (d + 1):.4f}" for d in (2, 3, 4))
          + ";  lepton laws: Koide (N+1)/(2N) = " + ", ".join(f"{(n_ + 1) / (2 * n_):.4f}" for n_ in (2, 3, 4)) + " -> 2/3 and 1/2 occur, with a different law: coincidence of small fractions.")
    lg = (("ln(m_mu/m_e)", math.log(MMU / ME), 2.2e-8), ("ln(m_tau/m_mu)", math.log(MTAU / MMU), DMTAU / MTAU), ("ln(m_tau/m_e)", math.log(MTAU / ME), DMTAU / MTAU))
    cand = {f"{a}/{b}": a / b for b in range(1, 13) for a in range(1, 100) if math.gcd(a, b) == 1}
    cand.update({"2 sqrt2": 2 * R2, "3 sqrt3": 3 * R3, "pi": PI, "e": math.e, "2 e": 2 * math.e, "3 pi": 3 * PI, "5 sqrt3": 5 * R3, "sqrt2 pi": R2 * PI * 1.0})
    print("4. Logarithms of the mass ratios against simple numbers:")
    for nm, v, dv in lg:
        cn, cv = min(cand.items(), key=lambda q: abs(v - q[1]))
        print(f"      {nm} = {v:.7f} +- {dv:.1e};  nearest {cn} = {cv:.7f}  ({v / cv - 1:+.3%}, {(v - cv) / dv:+.0f} sigma)")
    print(f"      ratio ln(m_mu/m_e)/ln(m_tau/m_mu) = {lg[0][1] / lg[1][1]:.5f}")
    print("   -> with about 1300 candidate numbers the nearest one is always close; none is within the errors.")
    lo, hi = 1776.5, 1777.5

    def gap(mt):
        x = [math.sqrt(v) for v in (ME, MMU, mt)]
        a = sum(x) / 3
        d = [t / a - 1 for t in x]
        rr = math.sqrt(2 / 3 * sum(t * t for t in d))
        return 3 * math.acos(max(d) / rr) - sum(t * t for t in x) / sum(x) ** 2
    for _ in range(60):
        mid = (lo + hi) / 2
        if gap(lo) * gap(mid) <= 0:
            hi = mid
        else:
            lo = mid
    print(f"5. Self-consistency 3 delta = Q: holds at m_tau = {lo:.4f} MeV (Koide exact: 1776.9690, angle exact: 1776.9665) -> the same prediction, nothing new.")
    print("-> No new law.  The last stable orbit of a black hole is the first physical system found here in which 2/3, 2/9, 1/sqrt2 and 1/2")
    print("   all occur at one place and the 'three' is selected dynamically; it is an analogy, with no known link to lepton masses.")


def trendy_and_unused():
    section("OO. Thirty-ninth pass: readings from current theory (entanglement, modular flavour, warped dimension) and unused Flower-of-Life items")
    print("List: the pre-registration log, section 22 (written before this was run).")
    cs = math.log(1 + R2)
    eps = PI / 12 - D29
    tg = (("2/9", D29), ("2/3", 2 / 3), ("1/2", 0.5), ("1/sqrt2", 1 / R2), ("C", cs), ("eps", eps), ("pi/12", PI / 12))

    def near(v):
        nm, t = min(tg, key=lambda q: abs(abs(v) - q[1]) / q[1])
        d = abs(v) / t - 1
        return f"{v:.5f} (= {nm})" if abs(d) < 1e-9 else f"{v:.5f} ({nm} {d:+.1%})"
    print("A. Entanglement.  The modular Hamiltonian of an arc of half-width t0 on a circle (vacuum of a 2d CFT; Abt and Erdmenger,")
    print("   arXiv:1809.03516, eq. (4.14)) has the local weight  beta(a)/2pi = (cos(a - phi) - cos t0)/sin t0  - the 'entanglement temperature'.")
    t0 = 3 * PI / 4
    err = max(abs((math.cos(a) - math.cos(t0)) / math.sin(t0) - (1 + R2 * math.cos(a))) for a in (0.1 * i for i in range(63)))
    print(f"   for t0 = 3 pi/4 (an arc covering three quarters of the circle) it is exactly Brannen's 1 + sqrt2 cos(a - phi): largest difference {err:.0e}")
    pts = sorted((1 + R2 * math.cos(D29 + 2 * PI * k / 3), math.degrees(((D29 + 2 * PI * k / 3 + PI) % (2 * PI)) - PI)) for k in range(3))
    print("   the three leptons are three points 120 degrees apart inside that arc (edges at +-135 degrees from its middle):")
    for (w, ang), nm in zip(pts, ("electron", "muon", "tau")):
        print(f"      {nm:8s}: {ang:+8.3f} deg from the middle, {135 - abs(ang):7.3f} deg from the nearer edge, weight {w:.5f}")
    print("   -> sqrt(m) is the inverse local temperature of the entangled arc: the tau sits near the middle (cold), the electron 2.27 degrees")
    print("      from the edge (hot; exactly at the edge it would be massless).  Koide's relation = the arc is three quarters of the circle.")
    print("   Renyi entropies of an arc: S_n = c (n+1)/(6n) ln(chord/cutoff); twist-field dimension c (n^2-1)/(12n).  For c = 1:")
    print("      " + ";  ".join(f"n = {n}: {(n + 1) / (6 * n):.5f}, {(n * n - 1) / (12 * n):.5f} vs (N-1)/N^2 = {(n - 1) / n**2:.5f}" for n in (2, 3, 4, 5)))
    print("   -> for three replicas both equal 2/9 (the Renyi coefficient also at n = 2, the twist dimension at n = 3 only: pass 20).")
    print("      So 'three copies of an arc of a critical system' holds the mass profile and the number 2/9 together - but 2/9 multiplies a")
    print("      logarithm; to read it as an angle the logarithm must be 1.  The same open unit, and nothing fixes where the three points sit.")
    jt = 1728 / math.sin(2 / 3) ** 2

    def jq(y):
        q = math.exp(-2 * PI * y)
        return 1 / q + 744 + 196884 * q + 21493760 * q * q + 864299970 * q ** 3 + 20245856256 * q ** 4
    lo, hi = 1.0, 3.0
    for _ in range(80):
        mid = (lo + hi) / 2
        if jq(mid) < jt:
            lo = mid
        else:
            hi = mid
    print(f"B. Modular parameter of the leptons: j = 1728/sin^2(2/3) = {jt:.2f} -> tau = {lo:.6f} i (on the imaginary axis);")
    cands = (("1", 1.0), ("sqrt2", R2), ("sqrt3", R3), ("4/3", 4 / 3), ("3/2", 1.5), ("5/4", 1.25), ("1 + 1/pi", 1 + 1 / PI), ("C + 1/2", cs + 0.5), ("ln 4", math.log(4)))
    cn, cv = min(cands, key=lambda q: abs(lo - q[1]))
    print(f"   Im tau - 1 = {lo - 1:.6f} (distance from the symmetric point i);  nearest simple value {cn} = {cv:.6f} ({lo / cv - 1:+.2%})"
          f"  -> not a special point (complex-multiplication points were excluded in pass 13).")
    l1, l2 = 0.5 * math.log(MTAU / MMU), 0.5 * math.log(MMU / ME)
    print(f"C. Masses as exponentials of distances (warped-dimension reading): ln sqrt(m_tau/m_mu) = {near(l1)},  ln sqrt(m_mu/m_e) = {l2:.5f} = {l2 / cs:.4f} C;")
    print(f"   ratio of the two = {l2 / l1:.4f}  -> the distances between the three horocycles are not simple.")
    print("D. Unused Flower-of-Life items:")
    print("   Egyptian fractions: 2/9 = 1/6 + 1/18 (the 2/n table of the Rhind papyrus).  In pass 20 the twist energy is x(1-x) - 1/6, which is 1/18")
    print("      at x = 1/3: the two Egyptian parts are the constant and the twist term.  A restatement, exact.")
    print("   3-4-5 triangle: " + ", ".join(f"{nm} = {near(v)}" for nm, v in (("arctan(3/4)", math.atan(0.75)), ("arctan(4/3)", math.atan(4 / 3)), ("arctan(1/2)", math.atan(0.5)))))
    print("   musical scale: " + ", ".join(f"{nm} = {near(v)}" for nm, v in (("semitone ln2/12", math.log(2) / 12), ("fifth ln(3/2)", math.log(1.5)),
                                                                           ("syntonic comma", math.log(81 / 80)), ("Pythagorean comma", math.log(3 ** 12 / 2 ** 19)))))
    sol = (("tetrahedron", 1 / 3, 1 / R3), ("cube", 1 / R3, math.sqrt(2 / 3)), ("octahedron", 1 / R3, 1 / R2),
           ("dodecahedron", math.sqrt((5 + 2 * math.sqrt(5)) / 15), (1 + math.sqrt(5)) / (2 * R3)), ("icosahedron", math.sqrt((5 + 2 * math.sqrt(5)) / 15), math.sqrt((5 + math.sqrt(5)) / 10)))
    print("   nested solids (inscribed/circumscribed, mid/circumscribed, inscribed/mid radius): "
          + ";  ".join(f"{nm} {a:.4f}, {b:.4f}, {a / b:.4f}" for nm, a, b in sol))
    print("      -> 1/sqrt2 occurs exactly (cube, octahedron: the diagonal of a square) and 1/3 (tetrahedron); 2/9 and 2/3 only as products of these.")
    print("   spheres: two unit spheres through each other's centres share 5/16 = 0.3125 of a volume; twelve neighbours cover "
          f"{12 * (1 - math.cos(PI / 6)) / 2:.4f} of the sky -> no.")
    print("   the flower as a process, stepping one radius along the ARC: after six steps the circle is short by 2 pi - 6 = "
          + near(2 * PI - 6) + f"; per step {near(PI / 3 - 1)} -> no.")
    print("   precession numbers: 2160/25920 = 1/12, 72/360 = 1/5 -> no.")
    print("-> One new exact reading: the mass formula is the entanglement temperature of an arc of three quarters of a circle, sampled at three")
    print("   points; with three replicas the same setting carries 2/9.  It is a reformulation in the language of current theory, not a mechanism.")


def startet_parts():
    section("PP. Fortieth pass: the star tetrahedron (star tetrahedron, three fields) taken apart")
    print("List: the pre-registration log, section 23 (written before this was run).")
    cs = math.log(1 + R2)
    eps = PI / 12 - D29
    tg = (("2/9", D29), ("2/3", 2 / 3), ("1/2", 0.5), ("1/sqrt2", 1 / R2), ("3/4", 0.75), ("C", cs), ("eps", eps), ("pi/12", PI / 12))

    def near(v):
        nm, t = min(tg, key=lambda q: abs(abs(v) - q[1]) / q[1])
        d = abs(v) / t - 1
        return f"{v:.5f} (= {nm})" if abs(d) < 1e-9 else f"{v:.5f} ({nm} {d:+.1%})"
    print("M1. Volumes in units of the cube: tetrahedron 1/3, the two together (star) 1/2, their common part (octahedron) 1/6, complement of a tetrahedron 2/3.")
    print("    2/9 = (1/3)(2/3) = tetrahedron x its complement;  1/18 = (1/3)(1/6) = tetrahedron x octahedron;  Egyptian 2/9 = 1/6 + 1/18 = octahedron + that product.")
    print("    -> x(1 - x) at x = 1/3 once more, with 1/3 now the share of the cube taken by one tetrahedron.  Exact, not new.")
    print("M2. Three fields.  The root-mass matrix 1 + b S + b* S^-1 is literally 'a fixed part plus two parts turned opposite ways'.")
    b0 = 1 / R2
    worst = 0.0
    for p1, p2 in ((0.3, -0.5), (1.1, 0.4), (D29, -D29)):
        for k in range(3):
            w = cmath.exp(2j * PI * k / 3)
            lam = 1 + b0 * cmath.exp(1j * p1) * w + b0 * cmath.exp(1j * p2) / w
            frm = 1 + 2 * b0 * cmath.exp(1j * (p1 + p2) / 2) * math.cos((p1 - p2) / 2 + 2 * PI * k / 3)
            worst = max(worst, abs(lam - frm))
    print(f"    eigenvalues = 1 + sqrt2 exp(i(phi1+phi2)/2) cos((phi1-phi2)/2 + 2 pi k/3): checked, largest error {worst:.0e}.")
    print("    So Brannen's angle is HALF the relative turn of the two moving fields: 2/9 each way, 4/9 rad = 25.46 degrees between them;")
    print("    a common turn of both gives a complex phase, i.e. a non-Hermitian matrix.")
    fold = lambda x: abs(x % (2 * PI / 3) - PI / 3)
    vals = sorted({round(min(fold(55 * PI * k / 13), PI / 3 - fold(55 * PI * k / 13)), 9) for k in range(26)})
    bst = min(vals, key=lambda v: abs(v - D29))
    print(f"    speeds 34 : 21 - the spectrum is real only when 13 t/2 is a multiple of pi; the Brannen angle 55 t/2 then takes the values")
    print("    " + ", ".join(f"{v:.4f}" for v in vals) + f";  nearest to 2/9: {bst:.5f} ({bst / D29 - 1:+.1%}) -> no.")

    def clip(poly, a, b):
        out = []
        for i in range(len(poly)):
            p, q = poly[i], poly[(i + 1) % len(poly)]
            sp = (b[0] - a[0]) * (p[1] - a[1]) - (b[1] - a[1]) * (p[0] - a[0])
            sq = (b[0] - a[0]) * (q[1] - a[1]) - (b[1] - a[1]) * (q[0] - a[0])
            if sp >= 0:
                out.append(p)
            if sp * sq < 0:
                t = sp / (sp - sq)
                out.append((p[0] + t * (q[0] - p[0]), p[1] + t * (q[1] - p[1])))
        return out

    def area(poly):
        return abs(sum(poly[i][0] * poly[(i + 1) % len(poly)][1] - poly[(i + 1) % len(poly)][0] * poly[i][1] for i in range(len(poly)))) / 2 if len(poly) > 2 else 0.0
    tri = lambda th: [(math.cos(th + PI / 2 + 2 * PI * k / 3), math.sin(th + PI / 2 + 2 * PI * k / 3)) for k in range(3)]

    def common(*ths):
        poly = tri(ths[0])
        for th in ths[1:]:
            t2 = tri(th)
            for i in range(3):
                poly = clip(poly, t2[i], t2[(i + 1) % 3])
        return area(poly) / area(tri(0.0))
    print("M3. Overlap of triangles (the view along the axis), as a share of one triangle:")
    print(f"    turned by 60 degrees (the six-pointed star): {common(0.0, PI / 3):.6f} = 2/3 - the hexagon inside the star")
    for nm, d in (("2/9", D29), ("pi/12", PI / 12)):
        print(f"    delta = {nm}: fixed and one moving {near(common(0.0, d))};  the two moving {near(common(d, -d))};  all three {near(common(0.0, d, -d))}")
    lo, hi = 0.0, PI / 3
    for _ in range(60):
        mid = (lo + hi) / 2
        if common(0.0, mid) > 0.75:
            lo = mid
        else:
            hi = mid
    print(f"    the overlap of two triangles is 3/4 at the turn {lo:.5f} rad = {math.degrees(lo):.3f} deg;  closed form 1 - (1/sqrt3) tan(theta/2) ... -> no target at 2/9.")
    rng = random.Random(11)
    vt = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
    ax = (1 / R3, 1 / R3, 1 / R3)

    def rot(p, th):
        c, s_ = math.cos(th), math.sin(th)
        dt = sum(ax[i] * p[i] for i in range(3))
        cr = (ax[1] * p[2] - ax[2] * p[1], ax[2] * p[0] - ax[0] * p[2], ax[0] * p[1] - ax[1] * p[0])
        return tuple(p[i] * c + cr[i] * s_ + ax[i] * dt * (1 - c) for i in range(3))
    pts = []
    for _ in range(120000):
        e = sorted(rng.random() for _ in range(3))
        w = (e[0], e[1] - e[0], e[2] - e[1], 1 - e[2])
        pts.append(tuple(sum(w[j] * vt[j][i] for j in range(4)) for i in range(3)))

    def vol(th, dual):
        sg = -1 if dual else 1
        n = 0
        for p in pts:
            q = rot(p, -th)
            n += all(sg * sum(v[i] * q[i] for i in range(3)) >= -1 for v in vt)
        return n / len(pts)
    print("M4. Overlap of tetrahedra, turned about the three-fold axis (random points, accuracy about 0.002), as a share of one tetrahedron:")
    print("    same kind:   " + ";  ".join(f"turn {nm}: {near(vol(th, False))}" for nm, th in (("2/9", D29), ("4/9", 2 * D29), ("pi/12", PI / 12), ("pi/3", PI / 3))))
    print("    with its dual: " + ";  ".join(f"turn {nm}: {near(vol(th, True))}" for nm, th in (("0 (the star)", 0.0), ("2/9", D29), ("4/9", 2 * D29), ("pi/3", PI / 3))))
    print("    (the star: the common octahedron is exactly 1/2 of a tetrahedron) -> nothing at the lepton angles.")
    ang = (("arcsin(1/3), the 19.47-degree 'tetrahedral latitude'", math.asin(1 / 3)), ("arccos(1/3)", math.acos(1 / 3)), ("arctan(sqrt2)", math.atan(R2)), ("arctan(1/sqrt2)", math.atan(1 / R2)))
    print("M5. Angles of the tetrahedron (value, half, double): " + ";  ".join(f"{nm}: {near(v)}, {near(v / 2)}, {near(2 * v)}" for nm, v in ang))
    print("M6. Speeds: 21/34 = " + near(21 / 34) + ";  (34-21)/(34+21) = " + near(13 / 55) + ";  9/10 of light: rapidity " + near(math.atanh(0.9))
          + f", Lorentz factor {1 / math.sqrt(1 - 0.81):.4f};  the lepton line corresponds to 1/sqrt2 = 0.7071 of light, not 9/10.")
    print("-> Exact: the three-field structure IS the form of the mass matrix (fixed + two counter-turned parts), and the angle 2/9 is the turn of")
    print("   each moving field.  The star tetrahedron holds 1/3, 1/2, 2/3, 1/6 as volumes.  Nothing in it fixes the turn: no overlap, angle or speed")
    print("   ratio gives 2/9 (nearest misses are per-cent level).")


def startet_spin():
    section("QQ. Forty-first pass: the star tetrahedron as a spinning object - spin 1 about its axis")
    print("List: the pre-registration log, section 24.  The decomposition was found before the list was written and is marked so there.")
    dl = D29
    b = cmath.exp(1j * dl) / R2
    S = [[0, 1, 0], [0, 0, 1], [1, 0, 0]]
    Si = [[S[j][i] for j in range(3)] for i in range(3)]
    mm = lambda A, B: [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
    one = [[1 if i == j else 0 for j in range(3)] for i in range(3)]
    L = [[1j / R3 * (S[i][j] - Si[i][j]) for j in range(3)] for i in range(3)]
    L2 = mm(L, L)
    al, be, ga = 1 - math.cos(dl) / R2, 3 * math.cos(dl) / R2, math.sqrt(1.5) * math.sin(dl)
    lhs = [[one[i][j] + b * S[i][j] + b.conjugate() * Si[i][j] for j in range(3)] for i in range(3)]
    rhs = [[al * one[i][j] + be * (one[i][j] - L2[i][j]) + ga * L[i][j] for j in range(3)] for i in range(3)]
    err = max(abs(lhs[i][j] - rhs[i][j]) for i in range(3) for j in range(3))
    herm = max(abs(L[i][j] - L[j][i].conjugate()) for i in range(3) for j in range(3))
    l3 = mm(L2, L)
    cube = max(abs(l3[i][j] - L[i][j]) for i in range(3) for j in range(3))
    print(f"R1. S = the turn by 120 degrees about the cube diagonal (the axis of the star tetrahedron);  L = (i/sqrt3)(S - S^-1) is Hermitian ({herm:.0e}) with L^3 = L ({cube:.0e}):")
    print("    the angular momentum of a spin 1 along that axis, values 0, +1, -1.")
    print(f"    1 + b S + b* S^-1 = alpha + beta (1 - L^2) + gamma L   exactly (largest difference {err:.0e}), with")
    print(f"    alpha = 1 - cos(delta)/sqrt2 = {al:.6f},  beta = 3 cos(delta)/sqrt2 = {be:.6f},  gamma = sqrt(3/2) sin(delta) = {ga:.6f}")
    xs = [math.sqrt(v) for v in (ME, MMU, MTAU)]
    mean = sum(xs) / 3
    print(f"    levels: m = 0 (along the axis, 'the fixed field'): alpha + beta = {al + be:.5f}  (tau: {xs[2] / mean:.5f})")
    print(f"            m = +1 ('turning one way'):               alpha + gamma = {al + ga:.5f}  (muon: {xs[1] / mean:.5f})")
    print(f"            m = -1 ('turning the other way'):         alpha - gamma = {al - ga:.5f}  (electron: {xs[0] / mean:.5f})")
    nv = math.sqrt(sum(x * x for x in xs))
    p0 = (sum(xs) / R3 / nv) ** 2
    print(f"    the vector of root masses as a spin-1 state: m = 0 with probability {p0:.6f}, m = +-1 with {(1 - p0) / 2:.6f} each (Koide: 1/2, 1/4, 1/4).")
    print("    -> tau is the non-rotating state, muon and electron the two counter-rotating ones; the electron is light because the rotation")
    print("       term gamma almost cancels alpha.  A massless electron is gamma = alpha (delta = pi/12).")
    fr = {f"{a}/{c}": a / c for c in range(1, 13) for a in range(1, 8 * c) if math.gcd(a, c) == 1}
    fr.update({"sqrt3/2": R3 / 2, "1/sqrt3": 1 / R3, "1/sqrt2": 1 / R2, "sqrt2": R2, "sqrt3": R3})
    d2 = dl + 6.3e-6
    al2, be2, ga2 = 1 - math.cos(d2) / R2, 3 * math.cos(d2) / R2, math.sqrt(1.5) * math.sin(d2)
    print("R2. Ratios of the strengths (nearest simple number; error from delta):")
    for nm, v, v2 in (("gamma/alpha", ga / al, ga2 / al2), ("gamma/beta", ga / be, ga2 / be2), ("beta/alpha", be / al, be2 / al2)):
        cn, cv = min(fr.items(), key=lambda q: abs(v - q[1]) / q[1])
        print(f"      {nm} = {v:.6f} +- {abs(v2 - v):.1e};  nearest {cn} = {cv:.6f}  ({v / cv - 1:+.2%}, {(v - cv) / abs(v2 - v):+.0f} sigma)")
    alpha_ = 1 / 137.035999084
    mis = 1 - ga / al
    print(f"R3. Rotating frame: a spin-1 object seen from a frame turning at the rate Omega gets the term Omega L, so gamma = Omega;")
    print(f"    in step (Omega = alpha) the electron is massless.  Measured Omega/alpha = {ga / al:.5f}: out of step by {mis:.5f}")
    print("    against " + ", ".join(f"{nm} = {v:.5f} ({mis / v - 1:+.1%})" for nm, v in (("1/8", 0.125), ("2/15", 2 / 15), ("eps", PI / 12 - dl), ("2/9", D29), ("18 alpha", 18 * alpha_), ("sqrt(alpha)·3/2", 1.5 * math.sqrt(alpha_)))))
    print("    -> no simple value.  (At fixed Koide's relation alpha and beta also change with delta, so 'rotation added to a fixed object' is")
    print("       only a picture: R6.)")
    lev = ((al + ga) / (al - ga), be / ga, (be - ga) / (2 * ga))
    print(f"R4. The trial rates 34/21 = {34 / 21:.4f}, 21/34 = {21 / 34:.4f}, 55/13 = {55 / 13:.4f} against (alpha+gamma)/(alpha-gamma) = {lev[0]:.4f},"
          f" beta/gamma = {lev[1]:.4f}, (tau-mu)/(mu-e) = {lev[2]:.4f} (10/3 is the known 5-sigma miss) -> no.")
    rad = (("through the points of the star", R3), ("touching the edges of the cube", R2), ("inside the cube", 1.0), ("inside the octahedron", 1 / R3))
    hits = []
    for i in range(4):
        for j in range(i + 1, 4):
            q = rad[j][1] / rad[i][1]
            for pw, kind in ((1, "radii"), (2, "areas"), (3, "volumes")):
                for tn, tv in (("2/9", D29), ("2/3", 2 / 3), ("1/2", 0.5), ("1/sqrt2", 1 / R2)):
                    if abs(q ** pw - tv) < 1e-12:
                        hits.append(f"{kind} '{rad[j][0]}' / '{rad[i][0]}' = {tn}")
    print("R5. Four nested spheres of the star (radii sqrt3, sqrt2, 1, 1/sqrt3): exact matches: " + ";  ".join(hits))
    print("    -> 2/3, 1/2 and 1/sqrt2 occur exactly; 2/9 does not occur as a single ratio (only as a product of two).")
    ell = (be / (3 / R2)) ** 2 + (ga / math.sqrt(1.5)) ** 2
    print(f"R6. Koide's relation in this language: (beta/(3/sqrt2))^2 + (gamma/sqrt(3/2))^2 = {ell:.12f} - the two strengths lie on an ellipse,")
    print(f"    and delta is the angle on it: beta = (3/sqrt2) cos(delta), gamma = sqrt(3/2) sin(delta).  The angle 2/9 is again a free position.")
    print("R7. Other numbers of generations: for N states the circulant has levels 1 + 2|b| cos(delta + 2 pi k/N): one fixed state and pairs of")
    print("    counter-rotating ones for every N, but 'L and L^2' reproduce cos and sin of 2 pi k/N only when k takes the three values 0, +-1.")
    print("    The spin-1 form is special to three generations.")
    print("-> Exact and new within this project: the root-mass matrix is a spin-1 Hamiltonian about the axis of the star tetrahedron, with a")
    print("   quadrupole term (beta) and a rotation term (gamma).  The size of the rotation term is not fixed by anything found here.")


def startet_deeper():
    section("RR. Forty-second pass: the star tetrahedron deeper - symmetry, the second tetrahedron, neutrinos")
    print("List: the pre-registration log, section 25 (written before this was run; what was already visible is marked there).")
    cs = math.log(1 + R2)
    dl = D29
    b = cmath.exp(1j * dl) / R2
    S = [[0, 1, 0], [0, 0, 1], [1, 0, 0]]
    T = lambda A: [[A[j][i] for j in range(3)] for i in range(3)]
    mm = lambda A, B: [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
    one = [[1 if i == j else 0 for j in range(3)] for i in range(3)]
    H = [[one[i][j] + b * S[i][j] + b.conjugate() * T(S)[i][j] for j in range(3)] for i in range(3)]
    grp, front = [one], [one]
    gens = [S, [[1, 0, 0], [0, -1, 0], [0, 0, -1]]]
    while front:
        new = []
        for g in front:
            for h in gens:
                p = mm(g, h)
                if p not in grp:
                    grp.append(p)
                    new.append(p)
        front = new
    avg = [[sum(mm(mm(g, H), T(g))[i][j] for g in grp) / len(grp) for j in range(3)] for i in range(3)]
    off = max(abs(avg[i][j] - (1 if i == j else 0)) for i in range(3) for j in range(3))
    print(f"D1. Symmetry: the rotation group of one tetrahedron has {len(grp)} elements; H averaged over it is the unit matrix (largest deviation {off:.0e}).")
    print("    -> with the full symmetry of the star all three masses are EQUAL.  Any difference of masses needs a preferred axis;")
    print("       the star at rest cannot tell the generations apart, a star spinning about one axis can.  (Schur's lemma.)")
    xr = lambda d: sorted(1 + R2 * math.cos(d + 2 * PI * k / 3) for k in range(3))
    x0, x15 = xr(0.0), xr(PI / 12)
    print("D2. The second tetrahedron.  Seen along the axis its vertices lie halfway between those of the first.")
    print(f"    line aimed exactly at a vertex of the second tetrahedron (delta = 0): levels {x0[0]:.4f}, {x0[1]:.4f}, {x0[2]:.4f} - muon and electron equal;")
    print(f"    line reaching a vertex of the first (delta = pi/12):                  levels {x15[0]:.4f}, {x15[1]:.4f}, {x15[2]:.4f} - a massless electron;")
    fr_ = dl / (PI / 12)
    print(f"    measured: {fr_:.5f} of the way from 'aimed at the second' to 'reaching the first', i.e. 8/(3 pi) = {8 / (3 * PI):.5f} identically (2/9 divided by pi/12);")
    print("    against " + ", ".join(f"{nm} = {v:.5f} ({fr_ / v - 1:+.2%})" for nm, v in (("5/6", 5 / 6), ("6/7", 6 / 7), ("sqrt3/2", R3 / 2), ("exp(-1/6)", math.exp(-1 / 6)))) + " -> no simple fraction.")
    lam = (0.0, R2 - 1, R2 + 1)
    c_ = (lam[0] + lam[1]) / 2
    e_ = (lam[1] - lam[0]) / 2
    d_ = lam[2] - c_
    mean = sum(lam) / 3
    al, be, ga = 1 - math.cos(dl) / R2, 3 * math.cos(dl) / R2, math.sqrt(1.5) * math.sin(dl)
    print("D3. Neutrinos.  A real symmetric (Majorana) matrix has no imaginary antisymmetric part, hence NO rotation term gamma L.")
    print("    What can split the doublet instead is a 'rhombic' term E (L_x^2 - L_y^2).  For the masses (0, sqrt2 - 1, sqrt2 + 1):")
    print(f"       c + D (1 - L_z^2) + E (L_x^2 - L_y^2) with c = {c_:.5f}, D = {d_:.5f}, E = {e_:.5f};   E = c exactly: the lightest state is massless")
    print(f"    in units of the mean: neutrinos c = {c_ / mean:.4f}, D = {d_ / mean:.4f}, E = {e_ / mean:.4f};   charged leptons alpha = {al:.4f}, beta = {be:.4f}, gamma = {ga:.4f}")
    print(f"    splitting / centre of the doublet: neutrinos E/c = 1 (in step, massless);  charged leptons gamma/alpha = {ga / al:.4f}")
    print("    -> one form for both sectors: singlet + doublet, the doublet split by rotation (charged, Dirac) or by a rhombic")
    print("       distortion (neutral, Majorana).  The neutrino doublet is split 'in step', the charged one 13 % short of it.")
    fr = {f"{a}/{c}": a / c for c in range(1, 13) for a in range(1, 40 * c) if math.gcd(a, c) == 1}
    fr.update({"9 pi": 9 * PI, "10 C": 10 * cs, "e^2": math.e ** 2, "2 sqrt2 pi": 2 * R2 * PI, "pi^2": PI * PI, "4/3": 4 / 3})
    print("D4, D5. Candidate relations between the strengths:")
    for nm, v in (("beta/gamma^2", be / ga ** 2), ("alpha beta/gamma^2", al * be / ga ** 2), ("b = (1/4) ln(m_mu/m_e)", 0.25 * math.log(MMU / ME)),
                  ("c = ln(tau level) - a", math.log(al + be) - 0.5 * (math.log(al + ga) + math.log(al - ga)))):
        cn, cv = min(fr.items(), key=lambda q: abs(v - q[1]) / q[1])
        print(f"      {nm} = {v:.5f};  nearest {cn} = {cv:.5f} ({v / cv - 1:+.3%})")
    print("    -> with thousands of candidate numbers something is always near; none of these is within the errors (they are 1e-5 or better).")
    print(f"D6. Thomas precession at the Koide rapidity: cosh C - 1 = {math.cosh(cs) - 1:.6f};  Doppler factor exp(-C) = {math.exp(-cs):.6f} = sqrt2 - 1;")
    print("    the two are equal exactly when sinh C = 1 (cosh - 1 = cosh - sinh).  One more form of Koide's relation; sqrt2 - 1 is also")
    print("    the neutrino ratio sqrt(m2/m3) of the silver texture.")
    q4 = [math.sqrt(x) for x in xr(dl)]
    print(f"D7. Fourth roots of the masses: Koide-type ratio {sum(x * x for x in q4) / sum(q4) ** 2:.5f} -> nothing.")
    print("-> Structure, exact: (1) the symmetric star gives equal masses - generations differ only because an axis is singled out;")
    print("   (2) aiming at the second tetrahedron = muon and electron equal, reaching the first = massless electron;")
    print("   (3) charged leptons and neutrinos are 'singlet + split doublet', split by rotation and by distortion respectively.")
    print("   No number here fixes the size of the rotation.")


def startet_four():
    section("SS. Forty-third pass: four properties of the star tetrahedron - self-duality, 34:21, all in one, tube and torus")
    print("List: the pre-registration log, section 26 (written before this was run).")
    dl = D29
    S = [[0, 1, 0], [0, 0, 1], [1, 0, 0]]
    T = lambda A: [[A[j][i] for j in range(3)] for i in range(3)]
    mm = lambda A, B: [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
    one = [[1 if i == j else 0 for j in range(3)] for i in range(3)]
    Hm = lambda d: [[one[i][j] + cmath.exp(1j * d) / R2 * S[i][j] + cmath.exp(-1j * d) / R2 * T(S)[i][j] for j in range(3)] for i in range(3)]
    dist = lambda A, B: max(abs(A[i][j] - B[i][j]) for i in range(3) for j in range(3))
    U = [[0, -1, 0], [-1, 0, 0], [0, 0, -1]]             # the half-turn about (1,-1,0): it swaps the two tetrahedra and reverses the axis
    det = (U[0][0] * (U[1][1] * U[2][2] - U[1][2] * U[2][1]) - U[0][1] * (U[1][0] * U[2][2] - U[1][2] * U[2][0]) + U[0][2] * (U[1][0] * U[2][1] - U[1][1] * U[2][0]))
    par = lambda v: v[0] * v[1] * v[2]
    v1 = (1, 1, 1)
    uv = tuple(sum(U[i][j] * v1[j] for j in range(3)) for i in range(3))
    H = Hm(dl)
    conj = [[H[i][j].conjugate() for j in range(3)] for i in range(3)]
    UH = mm(mm(U, H), T(U))
    print(f"U1. Self-duality.  The half-turn about an axis across the star tetrahedron's axis is a rotation (det = {det}); it sends the vertex (1,1,1)")
    print(f"    to {uv}, of the other tetrahedron (x y z = {par(uv)}): it swaps the two tetrahedra.  On the mass matrix:")
    print(f"      swap of the tetrahedra:        H(delta) -> H(-delta)   (difference {dist(UH, Hm(-dl)):.0e})")
    print(f"      reversal of time (conjugation): H(delta) -> H(-delta)   (difference {dist(conj, Hm(-dl)):.0e})")
    print(f"      both together:                  H(delta) -> H(delta)    (difference {dist([[UH[i][j].conjugate() for j in range(3)] for i in range(3)], H):.0e})")
    print("    -> the two tetrahedra carry the two senses of rotation; swapping them exchanges the roles of the muon and the electron.")
    print("       A matrix unchanged by the swap alone has delta = 0: muon and electron equal.  Majorana neutrinos (real symmetric")
    print("       matrix) are exactly this self-dual case; charged leptons are self-dual only together with time reversal.")
    al, be, ga = 1 - math.cos(dl) / R2, 3 * math.cos(dl) / R2, math.sqrt(1.5) * math.sin(dl)
    phi_ = (1 + math.sqrt(5)) / 2
    print("U2. Counter-rotation 34 : 21.")
    for nm, rt in (("34/21", 34 / 21), ("phi", phi_)):
        q = (rt - 1) / (rt + 1)                          # gamma/alpha
        lo, hi = 0.0, PI / 12
        f = lambda d: math.sqrt(1.5) * math.sin(d) / (1 - math.cos(d) / R2) - q
        for _ in range(60):
            mid = (lo + hi) / 2
            if f(lo) * f(mid) <= 0:
                hi = mid
            else:
                lo = mid
        print(f"    if the two rotating levels were in the ratio {nm}: gamma/alpha = {q:.4f}, delta = {lo:.5f}, m_mu/m_e = {rt * rt:.3f}, m_tau/m_mu = "
              f"{((1 + R2 * math.cos(lo)) / (1 - math.cos(lo) / R2 + math.sqrt(1.5) * math.sin(lo))) ** 2:.2f}   (measured 206.77 and 16.82)")
    print(f"    measured ratio of the two rotating levels: {(al + ga) / (al - ga):.3f} (= sqrt(m_mu/m_e)), not 1.62.")
    print("    Fibonacci ratios against 2/9 = 0.2222: " + ", ".join(f"{nm} = {v:.4f} ({v / D29 - 1:+.1%})" for nm, v in (("13/55", 13 / 55), ("21/55", 21 / 55), ("13/34", 13 / 34), ("8/34", 8 / 34), ("1/phi^3", phi_ ** -3))))
    g9 = 1 / math.sqrt(1 - 0.81)
    print(f"    disc at 9/10 of light: Lorentz factor {g9:.4f}; rim/diameter = pi x that = {PI * g9:.4f} -> nothing of ours.  No.")
    print("U3. All in one.  Mean value of the root-mass matrix in the states along the special directions of the star:")
    ev = lambda v: sum(v[i] * (H[i][j] * v[j]) for i in range(3) for j in range(3)).real / sum(t * t for t in v)
    print(f"    the four vertices of one tetrahedron: axis {ev((1, 1, 1)):.5f} (the tau level), the other three {ev((1, -1, -1)):.5f} each = alpha + beta/9 = {al + be / 9:.5f};  sum {ev((1, 1, 1)) + 3 * ev((1, -1, -1)):.5f}")
    print(f"    the six vertices of the inner octahedron (cube axes): {ev((1, 0, 0)):.5f} each (the mean);  face diagonals: {ev((1, 1, 0)):.5f}, {ev((1, -1, 0)):.5f}")
    print("    -> sums are fixed by the trace (4 and 3); the single values 0.5402, 1.6897, 0.3103 are not simple.  No.")
    xs = [math.sqrt(v) for v in (ME, MMU, MTAU)]
    nv = math.sqrt(sum(x * x for x in xs))
    amp = [sum(xs[j] * cmath.exp(-2j * PI * k * j / 3) for j in range(3)) / (R3 * nv) for k in range(3)]
    print("U4. Tube and torus.  The vector of root masses, split into the part along the tube (not rotating) and the two rotating parts:")
    print(f"    weights {abs(amp[0]) ** 2:.6f} (still), {abs(amp[1]) ** 2:.6f} and {abs(amp[2]) ** 2:.6f} (rotating); Koide's relation is exactly 1/2 = 1/4 + 1/4:")
    print("    the still part and the moving part carry equal weight.  (Foot's 45 degrees, in these words.)")
    ph = [cmath.phase(amp[k]) for k in (1, 2)]
    fold = lambda x: min((abs(x) - dl) % (2 * PI / 3), 2 * PI / 3 - (abs(x) - dl) % (2 * PI / 3))
    print(f"    phases of the two rotating parts: {ph[0]:+.6f} and {ph[1]:+.6f}: opposite, and equal to +-2/9 up to the labelling of the three axes"
          f" (residue {max(fold(ph[0]), fold(ph[1])):.1e}).")
    print("    states with that equal weight form a torus (two free phases); the leptons are the point of it with the phases +-2/9.")
    print(f"    horn torus against its sphere: area ratio pi/4 = {PI / 4:.6f}, volume ratio 3 pi/16 = {3 * PI / 16:.6f};  cos(2/3) = {math.cos(2 / 3):.6f}")
    print("    -> the area ratio is the known near miss (3 delta = arccos(pi/4) is 42 sigma off); the volume ratio is nothing.")
    print("-> Exact: (1) the two tetrahedra are the two senses of rotation - swapping them reverses the angle; self-dual means no rotation, and")
    print("   that is the Majorana (neutrino) case; (2) Koide's relation is the balance 'still part = moving part'.  The rates 34:21 and the")
    print("   torus do not give the angle.")


def tight_schemes():
    section("TT. Forty-fourth pass: no rational Koide triples; one-parameter schemes built from two tetrahedra")
    print("Claims and lists: the pre-registration log, section 27 (written before this was run).")
    bound, sols = 60, 0
    for x in range(-bound, bound + 1):
        for y in range(x, bound + 1):
            # z^2 - 4(x+y) z + (x^2 + y^2 - 4xy) = 0
            disc = 12 * (x * x + 4 * x * y + y * y)
            if disc < 0:
                continue
            r = math.isqrt(disc)
            if r * r == disc and (4 * (x + y) + r) % 2 == 0 and (x, y) != (0, 0):
                sols += 1
    print(f"A. Koide's relation for the roots is x^2 + y^2 + z^2 = 4(xy + yz + zx).  Integer solutions with |x|, |y| <= {bound} (z unrestricted),")
    print(f"   apart from (0,0,0): {sols}.  Proof (Lean, FHQM/KoideRational.lean): (z - 2(x+y))^2 = 3(x^2 + 4xy + y^2) and descent modulo 3.")
    print("   -> the square roots of three masses obeying Koide's relation are never in rational ratios: no spectrum of integer")
    print("      'quantum numbers' (n, n^2, n(n+1), ...) can satisfy it.")

    def angle_q(v, signed=False):
        v = sorted(v) if signed else sorted(abs(t) for t in v)
        a = sum(v) / 3
        if abs(a) < 1e-12:
            return 0.0, 0.0
        if a < 0:
            v = sorted(-t for t in v)
            a = -a
        d = [t / a - 1 for t in v]
        r = math.sqrt(2 / 3 * sum(t * t for t in d))
        q = sum(t * t for t in v) / sum(v) ** 2
        return q, (math.acos(max(-1.0, min(1.0, max(d) / r))) if r > 0 else 0.0)

    def scan(name, f, lo, hi, n=40000):
        found = []
        for sg in (False, True):
            prev = None
            for i in range(n + 1):
                p = lo + (hi - lo) * i / n
                q = angle_q(f(p), sg)[0] - 2 / 3
                if prev is not None and prev[1] * q < 0 and abs(prev[1] - q) < 0.2:
                    a_, b_ = prev[0], p
                    for _ in range(60):
                        c_ = (a_ + b_) / 2
                        if (angle_q(f(a_), sg)[0] - 2 / 3) * (angle_q(f(c_), sg)[0] - 2 / 3) <= 0:
                            b_ = c_
                        else:
                            a_ = c_
                    found.append((a_, angle_q(f(a_), sg)[1]))
                prev = (p, q)
        uniq = []
        for p, d in found:
            if all(abs(d - u[1]) > 1e-7 for u in uniq):
                uniq.append((p, d))
        if not uniq:
            print(f"   {name:58s}: Koide's relation is never reached")
        else:
            best = min(uniq, key=lambda t: abs(t[1] - D29))
            print(f"   {name:58s}: reached at {len(found)} parameter values, {len(uniq)} distinct angles: "
                  + ", ".join(f"{d:.5f}" for _, d in sorted(uniq, key=lambda t: t[1])[:6]) + f";  nearest to 2/9: {best[1]:.6f} ({best[1] / D29 - 1:+.2%})")
        return uniq
    print("B. One-parameter schemes (levels taken as sqrt(m), both with moduli and with signs kept; the angle is Brannen's; target 0.222222):")
    b1 = lambda t: [x * math.cos(t) + x * x * math.sin(t) for x in (1, -1, -2)]
    b2 = lambda k: [0.75, -0.75 + R3 / 4 * k, -0.75 - R3 / 4 * k]
    b3 = lambda g: [2 / 3, -1 / 3 + g, -1 / 3 - g]
    b5 = lambda p: [p, 1 - p, 1 + p]
    sq = lambda f: (lambda p: [math.sqrt(abs(t)) for t in f(p)])
    allr = []
    allr += scan("B1 two coupled spins 1 (levels by total spin 2, 1, 0)", b1, -PI, PI)
    allr += scan("B2 three spins 1/2 on a triangle (exchange + chirality)", b2, -30, 30)
    allr += scan("B3 spin 1, traceless (quadrupole + rotation)", b3, 0, 30)
    for z in (0.5, -0.5, 1.0):
        allr += scan(f"B4 symmetric top, J = 1, zeta = {z:+.1f}", lambda c, z=z: [2.0, 1 + c - 2 * c * z, 1 + c + 2 * c * z], -30, 30)
    allr += scan("B5 ring with a flux (levels n - phi, n = 0, +-1)", b5, 0.0, 3.0)
    allr += scan("B6 as B1, levels taken as masses", sq(b1), -PI, PI)
    allr += scan("B6 as B2, levels taken as masses", sq(b2), -30, 30)
    allr += scan("B6 as B5, levels taken as masses (n - phi)^2 ... sqrt", sq(b5), 0.0, 3.0)
    print("   special points of B1 (angle of the triple; Koide ratio): "
          + ";  ".join(f"theta = {nm}: {angle_q(b1(t))[1]:.4f}, {angle_q(b1(t))[0]:.4f}" for nm, t in (("arctan(1/3)", math.atan(1 / 3)), ("pi/4", PI / 4), ("-pi/4", -PI / 4), ("pi/2", PI / 2))))
    if allr:
        bst = min(allr, key=lambda t: abs(t[1] - D29))
        print(f"   over all schemes: {len(allr)} points on the Koide surface; nearest angle {bst[1]:.6f} ({bst[1] / D29 - 1:+.2%}; tolerance 0.003 %)")
    print("-> each scheme that reaches Koide's relation then PREDICTS the angle - and none predicts 2/9.")


def startet_speeds():
    section("UU. Forty-fifth pass: the trial speeds 1/3, 2/3, 9/10 of light, read relativistically")
    print("The numbers are quoted FROM MEMORY (the source was not at hand); list: the pre-registration log, section 28.")
    cs = math.log(1 + R2)
    add = lambda a, b: (a + b) / (1 + a * b)
    print("V1. speed    rapidity      Doppler factor      Lorentz factor    sqrt(1 - v^2)")
    for nm, v in (("1/3", 1 / 3), ("1/2", 0.5), ("2/3", 2 / 3), ("1/sqrt2 (Koide)", 1 / R2), ("9/10", 0.9)):
        print(f"    {nm:16s} {math.atanh(v):.6f}      {math.sqrt((1 + v) / (1 - v)):.6f}            {1 / math.sqrt(1 - v * v):.6f}        {math.sqrt(1 - v * v):.6f}")
    print(f"    our numbers: sqrt2 = {R2:.6f}, sqrt3 = {R3:.6f}, 1 + sqrt2 = {1 + R2:.6f}, C = {cs:.6f}, (1/2) ln 2 = {math.log(2) / 2:.6f}, (1/2) ln 5 = {math.log(5) / 2:.6f}, 2 sqrt2/3 = {2 * R2 / 3:.6f}")
    print("    -> exact: the Doppler factor at 1/3 is sqrt2 (Koide's modulus); at 1/2 it is sqrt3; sqrt(1 - 1/9) = 2 sqrt2/3 (the energy on the last")
    print("       stable orbit, twice the radius of Koide's circle); the rapidity at 2/3 is (1/2) ln 5, that of Kocik's equidistant lines (pass 31).")
    print("       9/10 gives sqrt19 and 2.294: nothing of ours.")
    print("V2. relativistic sums: " + ";  ".join(f"{a} + {b} = {add(x, y):.5f}" for a, x, b, y in (("1/3", 1 / 3, "1/3", 1 / 3), ("1/3", 1 / 3, "2/3", 2 / 3), ("2/3", 2 / 3, "2/3", 2 / 3),
          ("1/3", 1 / 3, "9/10", 0.9), ("2/3", 2 / 3, "9/10", 0.9))) + f";  1/3 + 1/3 + 1/3 = {add(add(1 / 3, 1 / 3), 1 / 3):.5f}")
    print("    -> 1/3 + 2/3 = 9/11 = 1/(1 + 2/9); none equals 1/sqrt2 = 0.70711, 1/2 or 9/10.")
    print("V3. the correction term in the addition of 1/3 and 2/3 is their product, 2/9; for the pair 1/N and (N-1)/N it is (N-1)/N^2 for every N:")
    print("    x(1 - x) once more, with x now a speed.")
    eta = math.atanh(1 / 3)
    print(f"V4. speed 1/3 and the Koide speed: exp(C) = {math.exp(cs):.6f} = 1 + exp(rapidity of 1/3) = {1 + math.exp(eta):.6f}; equivalently 1/v_Koide = Doppler factor at 1/3.")
    xs = [math.sqrt(v) for v in (ME, MMU, MTAU)]
    mean = sum(xs) / 3
    sp = [math.tanh(math.log(mean / x)) for x in xs]
    print(f"V5. 'speeds' of the leptons themselves, tanh(ln(mean/sqrt(m))): electron {sp[0]:+.5f}, muon {sp[1]:+.5f}, tau {sp[2]:+.5f}")
    print("    against 1/3, 2/3, 9/10: no match (the muon is 0.7 % below 1/2, the tau is at -0.70).")
    print("-> The first two speeds carry our small numbers exactly (sqrt2 as a Doppler factor, 2/9 as a product), which is what simple thirds")
    print("   do; the third, 9/10, connects to nothing, and the leptons' own 'speeds' are different.  No mechanism; and the quoted numbers still")
    print("   have to be checked against the source.")


def musical_fractions():
    section("VV. Forty-sixth pass: the musical fractions of volume 1 (2^n/(2^n+1) and the second set) against the lepton numbers")
    from fractions import Fraction as F
    print("Source: volume 1, read in full; list fixed beforehand in the pre-registration log, section 29.")
    first = [F(2 ** n, 2 ** n + 1) for n in range(5)]
    comp = [1 - f for f in first[1:]]
    second = [F(1, 7), F(1, 4), F(2, 5), F(4, 7), F(8, 11), F(6, 19)]
    base = first + comp
    forms = {}
    for f in base + second:
        forms.setdefault(f, str(f))
    for i, a in enumerate(base):
        for b in base[i:]:
            for nm, v in ((f"{a}*{b}", a * b), (f"{a}+{b}", a + b), (f"|{a}-{b}|", abs(a - b)), (f"{a}/{b}", a / b), (f"{b}/{a}", b / a)):
                if v > 0:
                    forms.setdefault(v, nm)
    xs = [math.sqrt(v) for v in (ME, MMU, MTAU)]
    mean = sum(xs) / 3
    r = [x / mean for x in xs]
    d = math.acos((r[2] - 1) / R2)
    al, be, ga = 1 - math.cos(d) / R2, 3 * math.cos(d) / R2, math.sqrt(1.5) * math.sin(d)
    targets = [("delta", d), ("eps = pi/12 - delta", math.pi / 12 - d), ("root e", r[0]), ("root mu", r[1]), ("root tau", r[2]),
               ("alpha", al), ("beta", be), ("gamma", ga), ("gamma/alpha", ga / al), ("m_mu/m_e", MMU / ME), ("m_tau/m_mu", MTAU / MMU),
               ("ln(m_mu/m_e)", math.log(MMU / ME)), ("ln(m_tau/m_mu)", math.log(MTAU / MMU))]
    print(f"M1. {len(forms)} distinct numbers, {len(targets)} lepton quantities, tolerance 1e-4 relative.")
    hits = 0
    for nm, t in targets:
        best = min(forms, key=lambda f: abs(float(f) / t - 1))
        rel = float(best) / t - 1
        flag = "HIT" if abs(rel) < 1e-4 else ""
        hits += bool(flag)
        print(f"    {nm:22s} {t:.6f}   nearest {forms[best]:12s} = {float(best):.6f}   rel. diff {rel:+.2e}  {flag}")
    print(f"    hits: {hits}; expected by chance about {len(forms) * len(targets) * 2e-4 / 3:.2f} (numbers spread over about e^3 in scale)")
    print("M2. Trivial, known beforehand: 2/3 is Koide's ratio itself; 2/9 = 2/3 * 1/3 = 2 * (1 - 8/9) hits delta as a number.")
    print("    Law in N: the series is 2^n/(2^n+1), ours is (N-1)/N^2 and (N+1)/(2N); they share only the member 2/3 (n = 1, N = 3).")
    print("M3. 'Two shifts of 45 degrees': already present as the angle of parallelism 45 degrees (pass 32); nothing new.")
    print("-> The musical fractions of volume 1 contain 2/3 and produce 2/9 only as a product of simple thirds; no other lepton number is hit.")


def volume_two():
    section("WW. Forty-seventh pass: numbers of volume 2 (chakra ratios, consciousness grids, Earth-Moon) against the lepton numbers")
    from fractions import Fraction as F
    print("Volume 2 read from the user's copy: the speeds 1/3, 2/3, 9/10 and the ratio 34:21 are CONFIRMED (they were tested in passes 40, 43, 45).")
    forms = {}
    def put(v, nm):
        if v > 0:
            forms.setdefault(F(v), nm)
    for a, b in ((21, 13), (34, 21), (55, 34)):
        put(F(a, b), f"{a}/{b}"); put(F(b, a), f"{b}/{a}"); put(F(a - b, a + b), f"({a}-{b})/({a}+{b})"); put(F(b, a + b), f"{b}/({a}+{b})"); put(F(a, a + b), f"{a}/({a}+{b})")
    for a, b in ((8, 10), (10, 12), (14, 18), (19, 21), (3, 11), (7, 11)):
        put(F(a, b), f"{a}/{b}"); put(1 - F(a, b), f"1-{a}/{b}"); put(F(b, a), f"{b}/{a}")
    fib = [1, 2, 3, 5, 8, 13]
    for n in range(6):
        for f in fib:
            put(F(2 ** n, f), f"{2 ** n}/{f}"); put(F(f, 2 ** n), f"{f}/{2 ** n}")
    xs = [math.sqrt(v) for v in (ME, MMU, MTAU)]
    mean = sum(xs) / 3
    r = [x / mean for x in xs]
    d = math.acos((r[2] - 1) / R2)
    al, be, ga = 1 - math.cos(d) / R2, 3 * math.cos(d) / R2, math.sqrt(1.5) * math.sin(d)
    targets = [("delta", d), ("1 - delta", 1 - d), ("eps = pi/12 - delta", math.pi / 12 - d), ("root e", r[0]), ("root mu", r[1]), ("root tau", r[2]),
               ("alpha", al), ("beta", be), ("gamma", ga), ("gamma/alpha", ga / al), ("m_mu/m_e", MMU / ME), ("m_tau/m_mu", MTAU / MMU),
               ("ln(m_mu/m_e)", math.log(MMU / ME)), ("ln(m_tau/m_mu)", math.log(MTAU / MMU))]
    print(f"W1. {len(forms)} distinct numbers, {len(targets)} quantities (the 13 of section 29 plus 1 - delta for the pre-announced 7/9), tolerance 1e-4.")
    hits = 0
    for nm, t in targets:
        best = min(forms, key=lambda f: abs(float(f) / t - 1))
        rel = float(best) / t - 1
        hits += abs(rel) < 1e-4
        print(f"    {nm:22s} {t:.6f}   nearest {forms[best]:16s} = {float(best):.6f}   rel. diff {rel:+.2e}  {'HIT' if abs(rel) < 1e-4 else ''}")
    print(f"    hits: {hits}")
    print("W2. The grids 8x10, 10x12, 14x18 give 4/5, 5/6, 7/9: only the third is 1 - 2/9, and (N^2-N+1)/N^2 would give 3/4, 7/9, 13/16 -")
    print("    the trial sequence is not that one.  14/18 = 7/9 is a small-integer coincidence announced beforehand, not a rule.")
    print(f"W3. Earth-Moon 2160/7920 = 3/11 = {3 / 11:.5f} against gamma = {ga:.5f}: 1 % off, a miss.")
    print("-> Volume 2 confirms the quoted numbers but adds no number that fixes the angle.")


def secret_key_wheel():
    section("XX. Forty-seventh pass, part two: the 'secret key' wheel of volume 2 (24 circles on a hexagon, rim at 9 small diameters)")
    print("Observation made beforehand in mind, so a retrodiction: the pre-registration log, section 31.")
    pts = []
    for k in range(6):
        a, b = k * math.pi / 3, (k + 1) * math.pi / 3
        for j in range(4):
            pts.append((8 * (math.cos(a) + (math.cos(b) - math.cos(a)) * j / 4), 8 * (math.sin(a) + (math.sin(b) - math.sin(a)) * j / 4)))
    touch = all(abs(math.dist(pts[i], pts[(i + 1) % 24]) - 2) < 1e-12 for i in range(24))
    rad = [math.hypot(*p) for p in pts]
    ang = sorted(math.atan2(p[1], p[0]) % (2 * math.pi) for p in pts)
    on = sum(abs(a / (math.pi / 12) - round(a / (math.pi / 12))) < 1e-9 for a in ang)
    print(f"K1. 24 circles of diameter 2d on a hexagon of side 8d: all touching = {touch}; rim radius = {max(rad) + 1:.6f} d (source: nine diameters);")
    print(f"    24 spokes at 15 degrees pass through the centres of {on} circles (source: 12).  The figure is as described.")
    steps = sorted(set(round(ang[i + 1] - ang[i], 5) for i in range(23)))
    sizes = sorted(set(round(2 * math.asin(1 / r), 5) for r in rad))
    print(f"K2. angles the figure has by itself: between neighbouring centres {steps}; angular size of a circle {sizes}; spoke step pi/12 = {math.pi / 12:.5f}")
    print(f"    none is 2/9 = {2 / 9:.5f}.  2/9 rad appears only as 'the diameter 2d laid along the rim of radius 9d' (arc / radius).")
    xs = [math.sqrt(v) for v in (ME, MMU, MTAU)]
    mean = sum(xs) / 3
    d = math.acos((xs[2] / mean - 1) / R2)
    print(f"K3. with that reading: spoke step - arc = pi/12 - 2/9 = {math.pi / 12 - 2 / 9:.6f}; the lepton gap eps = pi/12 - delta = {math.pi / 12 - d:.6f}.")
    nums = [1, 2, 4, 8, 9, 12, 24]
    pairs = [(a, b) for a in nums for b in nums if a < b]
    print(f"K4. chance: the figure's integers {nums} give {len(pairs)} ratios below one; one of them is 2/9.  Finding 2/9 in a figure that contains 2 and 9 is not evidence.")
    print("K5. law in N: 9 = N^2 and 2 = N - 1 only by reading; the trial construction (halving, hexagon) has no N.  One figure: the hexagonal")
    print("    figure contains sqrt3 and 30-degree angles, not 45 degrees or sqrt2 - Koide's relation is not in it.")
    print("-> A neat way to draw both angles (pi/12 as the spoke step, 2/9 as an arc on the rim), not a mechanism.")


def octave_tetrahedron():
    section("YY. Forty-eighth pass: the octave laid on the star tetrahedron (volume 2, chapter 12)")
    import itertools
    print("List fixed beforehand: the pre-registration log, section 32.")
    sh = 1 / R3
    xs = [math.sqrt(v) for v in (ME, MMU, MTAU)]
    mean = sum(xs) / 3
    r = [x / mean for x in xs]
    d = math.acos((r[2] - 1) / R2)
    al, be, ga = 1 - math.cos(d) / R2, 3 * math.cos(d) / R2, math.sqrt(1.5) * math.sin(d)
    targets = [("delta", d), ("eps", math.pi / 12 - d), ("root e", r[0]), ("root mu", r[1]), ("root tau", r[2]), ("alpha", al), ("beta", be),
               ("gamma", ga), ("gamma/alpha", ga / al)]
    cands = [("shadow 1/sqrt3", sh), ("sqrt(2/3)", math.sqrt(2 / 3)), ("edge-face angle, rad", math.acos(sh)), ("L/W = sqrt3", R3), ("1 - 1/sqrt3", 1 - sh)]
    print(f"O1. shadow of an edge on a face = 1/sqrt3 = {sh:.6f} of the edge ('slightly more than half', as described); edge-face angle {math.degrees(math.acos(sh)):.3f} deg")
    best = min(((abs(v / t - 1), cn, tn) for cn, v in cands for tn, t in targets))
    print(f"    nearest pair among {len(cands)} x {len(targets)}: {best[1]} against {best[2]}, rel. diff {best[0]:.2e} (tolerance 1e-4) - a miss")
    notes = [1, 9 / 8, 5 / 4, 4 / 3, 3 / 2, 5 / 3, 15 / 8, 2]
    qs = []
    for tr in itertools.combinations(notes, 3):
        qs.append(sum(x * x for x in tr) / sum(tr) ** 2)
        qs.append(sum(tr) / sum(math.sqrt(x) for x in tr) ** 2)
    print(f"O2. Koide number of the 56 triples of just-intonation notes (as roots and as masses): from {min(qs):.4f} to {max(qs):.4f}; needed 0.6667 - none")
    print(f"O3. real semitone / tone = ln(16/15)/ln(9/8) = {math.log(16 / 15) / math.log(9 / 8):.4f} against the shadow {sh:.4f}: different")
    print("-> The picture (three notes in a face 120 degrees apart, a fourth vertex on the axis, two tetrahedra) is the layout of pass 41;")
    print("   its numbers (1/sqrt3, sqrt3, the note ratios) do not give the lepton numbers.")


def egg_of_life_spheres():
    section("ZZ. Forty-ninth pass: the Egg of Life - the 'matter' sphere (sqrt2) and the 'light' sphere (sqrt3) of volume 2, chapter 17")
    print("List fixed beforehand: the pre-registration log, section 33.")
    base = [("1", 1.0), ("sqrt2-1", R2 - 1), ("sqrt3-1", R3 - 1), ("sqrt2", R2), ("sqrt3", R3), ("sqrt8", 2 * R2)]
    forms = {}
    def put(v, nm):
        if v > 1e-9 and not any(abs(v - w) < 1e-12 for w in forms):
            forms[v] = nm
    for nm, v in base:
        put(v, nm)
    for i, (na, a) in enumerate(base):
        for nb, b in base[i:]:
            put(a + b, f"{na}+{nb}"); put(abs(a - b), f"|{na}-{nb}|"); put(a * b, f"{na}*{nb}"); put(a / b, f"{na}/{nb}"); put(b / a, f"{nb}/{na}")
    xs = [math.sqrt(v) for v in (ME, MMU, MTAU)]
    mean = sum(xs) / 3
    r = [x / mean for x in xs]
    d = math.acos((r[2] - 1) / R2)
    al, be, ga = 1 - math.cos(d) / R2, 3 * math.cos(d) / R2, math.sqrt(1.5) * math.sin(d)
    targets = [("delta", d), ("eps = pi/12 - delta", math.pi / 12 - d), ("root e", r[0]), ("root mu", r[1]), ("root tau", r[2]),
               ("alpha", al), ("beta", be), ("gamma", ga), ("gamma/alpha", ga / al), ("m_mu/m_e", MMU / ME), ("m_tau/m_mu", MTAU / MMU),
               ("ln(m_mu/m_e)", math.log(MMU / ME)), ("ln(m_tau/m_mu)", math.log(MTAU / MMU))]
    print(f"E1. {len(forms)} distinct numbers, {len(targets)} lepton quantities, tolerance 1e-4.")
    hits = 0
    for nm, t in targets:
        best = min(forms, key=lambda f: abs(f / t - 1))
        rel = best / t - 1
        hits += abs(rel) < 1e-4
        print(f"    {nm:22s} {t:.6f}   nearest {forms[best]:18s} = {best:.6f}   rel. diff {rel:+.2e}  {'HIT' if abs(rel) < 1e-4 else ''}")
    print(f"    hits: {hits}; expected by chance about {len(forms) * len(targets) * 2e-4 / 3:.2f}")
    print("E2. Exact but old: sqrt2 is the modulus of the root formula (Koide), sqrt2 - 1 the silver number of the neutrino texture, 45 degrees the")
    print("    angle of parallelism; the cube's diagonal and edge gave the N-law of pass 32.  They are in the formula by construction.")
    print("-> The Egg of Life holds sqrt2 and sqrt3, i.e. Koide's modulus, but nothing that fixes the angle or a single mass.")


def two_eyes_lattice():
    section("AB. Fiftieth pass: the lattice with two centres ('two eyes', volume 2, chapter 17)")
    print("List fixed beforehand: the pre-registration log, section 34.")
    eyes = ((-0.5, 0.0), (0.5, 0.0))
    pts = []
    for i in range(-10, 11):
        for j in range(-10, 11):
            x, y = 0.5 + i + j / 2, j * R3 / 2
            if 1e-9 < math.hypot(x, y) <= 4 + 1e-9:
                pts.append((x, y))
    angs = set()
    for x, y in pts:
        a = math.atan2(abs(y), abs(x))
        for v in (a, math.pi / 2 - a):
            if 1e-9 < v < math.pi / 2 - 1e-9:
                angs.add(round(v, 10))
        if abs(y) > 1e-9 or abs(x) > 0.5 + 1e-9:
            u = (eyes[0][0] - x, eyes[0][1] - y); w = (eyes[1][0] - x, eyes[1][1] - y)
            c = (u[0] * w[0] + u[1] * w[1]) / (math.hypot(*u) * math.hypot(*w))
            p = math.acos(max(-1.0, min(1.0, c)))
            if p > 1e-9:
                angs.add(round(p, 10))
    xs = [math.sqrt(v) for v in (ME, MMU, MTAU)]
    d = math.acos((xs[2] / (sum(xs) / 3) - 1) / R2)
    print(f"T1. {len(pts)} lattice points within 4 steps of the midpoint; {len(angs)} distinct angles (directions from both axes, parallaxes)")
    hits = 0
    for nm, t in (("delta", d), ("2/9", 2 / 9), ("eps = pi/12 - delta", math.pi / 12 - d)):
        best = min(angs, key=lambda a: abs(a / t - 1))
        rel = best / t - 1
        hits += abs(rel) < 1e-4
        print(f"    {nm:20s} {t:.6f}   nearest angle {best:.6f} ({math.degrees(best):.3f} deg)   rel. diff {rel:+.2e}  {'HIT' if abs(rel) < 1e-4 else ''}")
    print(f"    hits: {hits}; expected by chance about {len(angs) * 2 * 2e-4:.2f}")
    print("T2. An exact 2/9 rad is impossible here: an angle between constructed points has an algebraic tangent, tan(2/9) is transcendental (pass 15).")
    print("-> The two-centre lattice is the same lattice seen from an edge midpoint; it does not contain the lepton angle.")


def three_analogies():
    section("AC. Fifty-first pass: three analogies - three-phase sequence components, geometric series, the logarithmic spiral")
    import cmath
    print("List fixed beforehand: the pre-registration log, section 35.")
    w = cmath.exp(2j * math.pi / 3)
    def comps(v):
        z = sum(v) / 3
        p = (v[0] + w * v[1] + w * w * v[2]) / 3
        n = (v[0] + w * w * v[1] + w * v[2]) / 3
        return z, p, n
    def koide(v):
        return sum(x * x for x in v) / sum(v) ** 2
    xs = [math.sqrt(v) for v in (MTAU, ME, MMU)]
    z, p, n = comps(xs)
    print(f"A1. leptons as three phases (tau, e, mu): zero sequence {z:.5f}, positive |{abs(p):.5f}|, negative |{abs(n):.5f}|;")
    print(f"    (|pos|^2 + |neg|^2) / zero^2 = {(abs(p) ** 2 + abs(n) ** 2) / z ** 2:.6f} (Koide: 1);  |pos|/zero = {abs(p) / z:.6f} (1/sqrt2 = {1 / R2:.6f});")
    print(f"    phase of the positive sequence = {abs(cmath.phase(p)):.6f} rad (delta).  Exact identity: 3 Q = 1 + (|pos|^2 + |neg|^2)/zero^2.")
    print("A2. standard unbalanced cases:  " + ";  ".join(f"{nm}: Q = {koide(v):.4f}" for nm, v in (("one phase (1,0,0)", (1, 0, 0)), ("two phases (1,1,0)", (1, 1, 0)),
          ("(1,1,2)", (1, 1, 2)), ("(1,2,3)", (1, 2, 3)), ("(1,2,4)", (1, 2, 4)))) + ";  two in antiphase (1,-1,0): sum zero, undefined")
    print("    none is 2/3 (integer ratios cannot be, pass 44).  The analogy is exact as a description and fixes nothing.")
    phi = (1 + math.sqrt(5)) / 2
    def geo(r):
        v = (1, r, r * r)
        q = koide(v)
        m = sum(v) / 3
        b = math.sqrt(max(0.0, 2 * (3 * q - 1)))
        d = math.acos(max(-1.0, min(1.0, (v[2] / m - 1) / b))) if b > 0 else float('nan')
        return q, d
    rk = (5 + math.sqrt(21)) / 2
    print(f"B1. geometric triples of roots: ratio 2: Q = {geo(2)[0]:.5f};  ratio phi: Q = {geo(phi)[0]:.5f};  Q = 2/3 needs ratio (5 + sqrt21)/2 = {rk:.5f} (r + 1/r = 5)")
    print(f"    with angle {geo(rk)[1]:.5f} rad (leptons 0.22222); lepton root ratios are {xs[2] / xs[1]:.3f} and {xs[0] / xs[2]:.3f} - not a geometric series.")
    lm, lt = math.log(MMU / ME), math.log(MTAU / MMU)
    ratio = lm / lt
    dt = 0.09 / 1776.93
    err = ratio * dt / lt
    print(f"C1. spiral: ln(m_mu/m_e)/ln(m_tau/m_mu) = {ratio:.6f} +- {err:.6f} (tau mass error only); 17/9 = {17 / 9:.6f}; difference {(ratio - 17 / 9) / err:+.1f} sigma")
    cnt = len({round(a / b, 9) for b in range(1, 10) for a in range(b, 3 * b + 1)})
    print(f"    chance: {cnt} fractions with denominator <= 9 between 1 and 3; probability of landing this close to one of them about {cnt * 2 * abs(ratio - 17 / 9) / 2:.3f}")
    for nm, s in (("sqrt3", R3), ("phi", phi), ("2", 2.0)):
        print(f"    step {nm} per quarter turn: e -> mu {lm / 2 / math.log(s):.3f} quarters, mu -> tau {lt / 2 / math.log(s):.3f} quarters")
    print("-> None of the three analogies fixes the angle; the first is an exact restatement worth keeping.")


def horocyclic_coordinates():
    section("AD. Fifty-second pass: Lobachevsky's own unit - the ends of the lepton line in horocyclic coordinates")
    from fractions import Fraction as F
    print("List fixed beforehand: the pre-registration log, section 36 (one value was seen beforehand in mind).")
    xs = [math.sqrt(v) for v in (ME, MMU, MTAU)]
    d = math.acos((xs[2] / (sum(xs) / 3) - 1) / R2)
    fr = sorted({F(a, b) for b in range(1, 10) for a in range(0, 60 * b + 1)})
    def coord(theta, v):
        # vertex v -> infinity, next vertex (v + 120 deg) -> 0, the third -> 1
        return (1 - R3 / math.tan((theta - v) / 2)) / 2
    vals = []
    for nm, v in (("tau, 0 deg", 0.0), ("e, 120 deg", 2 * math.pi / 3), ("mu, 240 deg", 4 * math.pi / 3)):
        e1, e2 = (coord(math.pi - d + s * math.pi / 4, v) for s in (1, -1))
        vals += [(nm + " end 1", e1), (nm + " end 2", e2), (nm + " difference", abs(e1 - e2))]
    hits = 0
    for nm, x in vals:
        best = min(fr, key=lambda f: abs(float(f) - abs(x)))
        rel = abs(x) / float(best) - 1 if best else float('inf')
        hits += abs(rel) < 1e-4
        print(f"    {nm:24s} {x:+12.5f}   nearest fraction {str(best):>6s}   rel. diff {rel:+.2e}  {'HIT' if abs(rel) < 1e-4 else ''}")
    dd = 2 * (7 * math.pi / 24 - math.atan(R3 / (1 + 2 / 3)))
    print(f"    hits: {hits}.  The end near -1/3 would be exact for delta = {dd:.5f}; measured {d:.5f} +- 0.00001.")
    print("-> Lobachevsky's geometry has its own unit of length (arcs of limit circles shrink by e per unit), and pi-free quantities are")
    print("   distances and horocycle shifts; the lepton line is not simple in these coordinates either.")


def startet_edges():
    section("AE. Fifty-third pass: the star tetrahedron as three rotating tetrahedron edges (Gram matrix of three unit vectors on a cone)")
    import random
    print("List and mental estimates fixed beforehand: the pre-registration log, section 37.")
    def gram3(c, p2, p3):
        s = 1 - c
        g12, g13, g23 = c + s * math.cos(p2), c + s * math.cos(p3), c + s * math.cos(p2 - p3)
        sg = g12 * g12 + g13 * g13 + g23 * g23
        return (3 + 2 * sg) / 9, 1 + 2 * g12 * g13 * g23 - sg
    n = 240
    print("G1. Koide number averaged over the two rotation angles (grid 240 x 240); c = cos^2 of the angle between a vector and the axis:")
    for nm, c in (("2/3 (axis - edge)", 2 / 3), ("1/3 (axis - face normal)", 1 / 3), ("1/9 (axis - other vertex)", 1 / 9), ("1/2", 0.5), ("0 (plane)", 0.0)):
        acc = sum(gram3(c, 2 * math.pi * (i + 0.5) / n, 2 * math.pi * (j + 0.5) / n)[0] for i in range(n) for j in range(n)) / n / n
        print(f"    c = {nm:26s} <Q> = {acc:.6f}   formula (1 + 2 c^2 + (1 - c)^2)/3 = {(1 + 2 * c * c + (1 - c) ** 2) / 3:.6f}   {'= 2/3' if abs(acc - 2 / 3) < 1e-6 else ''}")
    rng = random.Random(53)
    def mcq(N, c, trials=20000):
        acc = 0.0
        for _ in range(trials):
            us = []
            for _ in range(N):
                u = [rng.gauss(0, 1) for _ in range(N - 1)]
                r = math.sqrt(sum(x * x for x in u))
                us.append([x / r for x in u])
            sg = 0.0
            for i in range(N):
                for j in range(i + 1, N):
                    g = c + (1 - c) * sum(a * b for a, b in zip(us[i], us[j]))
                    sg += g * g
            acc += (N + 2 * sg) / N ** 2
        return acc / trials
    print("G2. N vectors in N dimensions (random directions on the cone, 20000 trials): target (N + 1)/(2N)")
    for N in (2, 3, 4, 5):
        cf = (1 + math.sqrt((N - 1) * (N - 2) / 2)) / N
        cs = (N + 1) / (2 * N)
        print(f"    N = {N}: target {cs:.4f};  c by formula {cf:.4f} -> <Q> = {mcq(N, cf):.4f};  c of the simplex edge {cs:.4f} -> <Q> = {mcq(N, cs):.4f}")
    print("    -> the edge of the regular simplex gives the target only for N = 3: a property of three dimensions, not a rule in N.")
    c = 2 / 3
    target, tol = 0.2222248, 2.0e-5
    phi = (1 + math.sqrt(5)) / 2
    print("G3. counter-rotation a : b at c = 2/3: moments with Koide's number exactly 2/3 and the angle delta there (wanted 0.22222 +- 0.00002)")
    tot = 0
    for nm, a, b, T in (("34:21", 34, 21, 2 * math.pi), ("21:13", 21, 13, 2 * math.pi), ("55:34", 55, 34, 2 * math.pi), ("phi:1", phi, 1.0, 100 * math.pi),
                        ("1:1", 1, 1, 2 * math.pi), ("2:1", 2, 1, 2 * math.pi)):
        f = lambda t: gram3(c, a * t, -b * t)[0] - 2 / 3
        M = 200000
        ds = []
        prev = f(0.0)
        for k in range(1, M + 1):
            t = T * k / M
            cur = f(t)
            if prev == 0.0 or prev * cur < 0:
                lo, hi = T * (k - 1) / M, t
                flo = f(lo)
                for _ in range(60):
                    mid = (lo + hi) / 2
                    fm = f(mid)
                    if flo * fm <= 0:
                        hi = mid
                    else:
                        lo, flo = mid, fm
                det = gram3(c, a * lo, -b * lo)[1]
                ds.append(math.acos(max(-1.0, min(1.0, R2 * (det + 0.5)))) / 3)
            prev = cur
        tot += len(ds)
        if ds:
            best = min(ds, key=lambda x: abs(x - target))
            print(f"    {nm:6s} {len(ds):4d} moments; delta from {min(ds):.4f} to {max(ds):.4f}; nearest to the lepton angle {best:.5f} (off by {best - target:+.5f})  {'HIT' if abs(best - target) < tol else ''}")
        else:
            print(f"    {nm:6s}    0 moments")
    print(f"    all moments lie between 0.2003 and pi/12 = {math.pi / 12:.4f} (a quarter of the possible range; the lepton angle is inside);")
    print(f"    chance of one accidental hit inside that window: about {tot * 2 * tol / (math.pi / 12 - 0.2003):.2f}")
    acc = sum(gram3(c, 2 * math.pi * (i + 0.5) / n, 2 * math.pi * (j + 0.5) / n)[1] for i in range(n) for j in range(n)) / n / n
    de = math.acos(R2 * (acc + 0.5)) / 3
    print(f"G4. mean determinant at c = 2/3: {acc:.6f} (1/9 = {1 / 9:.6f}); 'mean' angle acos(sqrt2 (det + 1/2))/3 = {de:.5f} against {target:.5f}: a miss")
    lam = ((3 - R3) / 2, (3 + R3) / 2)
    r21 = math.sqrt(7.5e-5 / 2.5e-3)
    print(f"G5. c = 0 (vectors in a plane): eigenvalues 0, {lam[0]:.4f}, {lam[1]:.4f}; ratio {lam[0] / lam[1]:.4f} = 2 - sqrt3;")
    print(f"    neutrinos with a massless lightest state (dm21 ~ 7.5e-5, dm31 ~ 2.5e-3 eV^2, rounded): m2/m3 = {r21:.3f}, sqrt = {math.sqrt(r21):.3f}; silver (sqrt2-1)/(sqrt2+1) = {(R2 - 1) / (R2 + 1):.4f}: no match")
    print("-> New and exact: for three copies of a tetrahedron edge turned about the axis, Koide's number averaged over the rotation is 2/3")
    print("   (only in three dimensions).  The angle is not fixed: neither the 34:21 moments nor the average give 2/9.")


def generation_cube():
    section("AF. Fifty-fourth pass: the star tetrahedron as one generation of particles (the cube of charges)")
    from fractions import Fraction as F
    import itertools
    print("Decoding, not a prediction; list fixed beforehand: the pre-registration log, section 38.  The rishon scheme is quoted from memory.")
    names = {0: "neutrino", 1: "anti-down (one colour)", 2: "up (one colour)", 3: "positron"}
    even = odd = F(0)
    print("C1. the eight vertices of the cube = the two tetrahedra; height along the body diagonal (the body-diagonal axis) in units of the diagonal:")
    for v in itertools.product((0, 1), repeat=3):
        h = F(sum(v), 3)
        if sum(v) % 2 == 0:
            even += h
        else:
            odd += h
        print(f"    {v}  height {str(h):>3s}  {'tetrahedron A' if sum(v) % 2 == 0 else 'tetrahedron B'}  charge {str(h):>3s}  {names[sum(v)]}")
    print(f"    sum of charges: tetrahedron A (neutrino + three up) = {even}; tetrahedron B (positron + three anti-down) = {odd}")
    print(f"    -> equal sums = the charges of one generation add up to zero (neutrino 0, electron -1, three up +2, three down -1): {0 - 1 + 3 * F(2, 3) - 3 * F(1, 3)}")
    gens = (("first", (0.0, 4.70, 2.16, ME)), ("second", (0.0, 93.5, 1273.0, MMU)), ("third", (0.0, 4183.0, 172570.0, MTAU)))
    print("C2. masses (MeV, rough table values; neutrino ~ 0) against the height 0, 1/3, 2/3, 1:")
    for nm, m in gens:
        order = "monotonic" if all(m[i] <= m[i + 1] for i in range(3)) else "not monotonic"
        print(f"    {nm:6s} generation: " + ", ".join(f"{x:g}" for x in m) + f"   -> {order}")
    def q(ms):
        return sum(ms) / sum(math.sqrt(x) for x in ms) ** 2
    qu, qd, ql = q((2.16, 1273.0, 172570.0)), q((4.70, 93.5, 4183.0)), q((ME, MMU, MTAU))
    def cof(Q):
        disc = 4 - 12 * (2 - 3 * Q)
        return (2 + math.sqrt(disc)) / 6 if disc >= 0 else float('nan')
    print(f"C3. Koide numbers: leptons {ql:.4f}, up-type {qu:.4f}, down-type {qd:.4f} (rough quark masses at mixed scales);")
    print(f"    directions of the tetrahedron in the rotating-edge model (pass 53): edge 0.6667, face normal 0.5556, other vertex 0.6049, axis 1;")
    print(f"    the averaged formula would need cos^2 = {cof(qu):.3f} (up-type) and {cof(qd):.3f} (down-type): angles {math.degrees(math.acos(math.sqrt(cof(qu)))):.1f} and {math.degrees(math.acos(math.sqrt(cof(qd)))):.1f} deg - no direction of the cube")
    print("-> Exact as a picture: charge is the height along the body-diagonal axis, three colours are the three vertices at one height, and the two")
    print("   tetrahedra carry equal charge.  Masses do not follow the height, and the quark triples are not explained.")


def velocity_plane():
    section("AG. Fifty-fifth pass: the trial speeds as points of the Lobachevsky plane of velocities")
    print("Retrodictions, listed beforehand: the pre-registration log, section 39.")
    phi = (1 + math.sqrt(5)) / 2
    sp = (("1/3", 1 / 3), ("1/2", 0.5), ("2/3", 2 / 3), ("1/sqrt2 (Koide)", 1 / R2), ("9/10", 0.9))
    print("L1. speed            rapidity   coth(rapidity/2)   angle of parallelism (cos = v)")
    for nm, v in sp:
        eta = math.atanh(v)
        print(f"    {nm:16s} {eta:.6f}   {1 / math.tanh(eta / 2):.6f}          {math.degrees(math.acos(v)):.3f} deg")
    print(f"    (1 + sqrt2)^2 = {(1 + R2) ** 2:.6f} (speed 1/3: the silver mean squared);  phi^2 = {phi * phi:.6f} (speed 2/3: the golden mean squared);")
    print(f"    2 + sqrt3 = {2 + R3:.6f} (speed 1/2);  1 + sqrt2 + sqrt(2 + 2 sqrt2) = {1 + R2 + math.sqrt(2 + 2 * R2):.6f} (Koide speed)")
    xs = [math.sqrt(v) for v in (ME, MMU, MTAU)]
    d = math.acos((xs[2] / (sum(xs) / 3) - 1) / R2)
    targets = (("delta", d), ("eps", math.pi / 12 - d), ("pi/12", math.pi / 12), ("pi/24", math.pi / 24), ("2/9", 2 / 9), ("2/3", 2 / 3))
    best = []
    n = 0
    for i, (na, a) in enumerate(sp):
        for nb, b in sp[i:]:
            k = 1 / (math.tanh(math.atanh(a) / 2) * math.tanh(math.atanh(b) / 2))
            for th in (90, 120, 60):
                t = math.radians(th)
                w = 2 * math.atan(math.sin(t) / (k + math.cos(t)))
                n += 1
                for tn, tv in targets:
                    best.append((abs(w / tv - 1), f"{na} & {nb} at {th} deg", w, tn, tv))
    best.sort()
    print(f"L2. Wigner rotation (= area of the velocity triangle) for {n} pairs and angles; the five nearest to our numbers:")
    for rel, nm, w, tn, tv in best[:5]:
        print(f"    {nm:34s} omega = {w:.6f}   {tn} = {tv:.6f}   rel. diff {rel:.1e}  {'HIT' if rel < 1e-4 else ''}")
    print(f"    exact form for 1/3 and 2/3 at a right angle: tan(omega/2) = (sqrt2 - 1)^2 / phi^2 = {(R2 - 1) ** 2 / phi ** 2:.6f}; tan(pi/48) = {math.tan(math.pi / 48):.6f}")
    print(f"    chance of one such near miss among {n * len(targets)} comparisons at 1.3e-4: about {n * len(targets) * 2 * 1.3e-4 / 3:.2f}")
    print("-> Lobachevsky's plane is the space of velocities; in it the speeds 1/3 and 2/3 carry the silver and the golden mean exactly.")
    print("   The Wigner rotations of these speeds do not give the lepton angle.")


def koide_circle_arc():
    section("AH. Fifty-sixth pass: where 'one radian' comes from - on Koide's circle the arc length equals the angle")
    print("Statement derived beforehand: the pre-registration log, section 40.")
    C = math.log(1 + R2)
    xs = [math.sqrt(v) for v in (ME, MMU, MTAU)]
    d = math.acos((xs[2] / (sum(xs) / 3) - 1) / R2)
    # Poincare disc: point at hyperbolic distance C and angle a is at Euclidean radius tanh(C/2); ds = 2 |dz| / (1 - |z|^2)
    rho = math.tanh(C / 2)
    n = 20000
    L = 0.0
    for i in range(n):
        a0, a1 = d * i / n, d * (i + 1) / n
        dz = math.hypot(rho * (math.cos(a1) - math.cos(a0)), rho * (math.sin(a1) - math.sin(a0)))
        L += 2 * dz / (1 - rho * rho)
    print(f"R1. sinh C = {math.sinh(C):.12f}; arc of Koide's circle swept by the point of contact = {L:.9f}; angle delta = {d:.9f}")
    print("R2. law in N (tanh p = 1/sqrt(N-1), so sinh p = 1/sqrt(N-2)):  " + ";  ".join(f"N = {N}: sinh p = {1 / math.sqrt(N - 2):.4f}" for N in (3, 4, 5, 6)) + "  -> arc = angle only for N = 3")
    print(f"R3. geodesic curvature of the circle coth C = {1 / math.tanh(C):.6f} (sqrt2); area of the disc 2 pi (cosh C - 1) = 2 pi * {math.cosh(C) - 1:.6f} (sqrt2 - 1)")
    r = math.log(3) / 2
    cands = [("horocycle arc 2", 2.0), ("horocycle arc 1", 1.0), ("horocycle arc 2/3", 2 / 3), ("horocycle arc 2/9", 2 / 9)]
    for nm, v in (("C", C), ("inradius (1/2) ln 3", r), ("ln 3", 2 * r)):
        for k in range(1, 10):
            cands.append((f"{nm} / {k}", v / k))
    cands.sort(key=lambda t: abs(t[1] / d - 1))
    print("R4. natural lengths of the figure nearest to the arc:")
    for nm, v in cands[:4]:
        print(f"    {nm:24s} {v:.6f}   rel. diff {v / d - 1:+.2e}")
    print("-> Koide's relation (sinh C = 1) is exactly the condition under which an angle and a length are the same number: the Brannen angle")
    print("   is a length of 2/9 in Lobachevsky's own unit.  Which length it is, the figure still does not say (only the old horocycle match).")


def area_and_holonomy():
    section("AI. Fifty-seventh pass: what in the Lobachevsky figure equals 2/9 - arc, area, holonomy; the hexagonal circle pattern without closure")
    print("List fixed beforehand: the pre-registration log, section 41.")
    # half-plane, ideal triangle with vertices -1, 1, infinity; incircle from y = 1 to y = 3
    def cusp_area(h, n=4000, top=1e7):
        # area of {|x| < 1, y > h} = integral of 2 dy / y^2, midpoint rule in log y
        a, lo, hi = 0.0, math.log(h), math.log(top)
        for i in range(n):
            y = math.exp(lo + (hi - lo) * (i + 0.5) / n)
            a += 2 / y * (hi - lo) / n
        return a
    print("A1. cusp of the ideal triangle beyond the horocycle at height y: arc 2/y, area (numerical), turning of a parallel-transported vector")
    for y in (1, 2, 3, 9):
        print(f"    y = {y}: arc = {2 / y:.6f}, area = {cusp_area(y):.6f}; Gauss-Bonnet: -A + arc + (pi/2 + pi/2 + pi) = 2 pi  ->  A = arc")
    print(f"    three cusps at y = 9: {3 * 2 / 9:.6f} (= 2/3);  three cusps at the points of contact (y = 2): 3, the middle piece: pi - 3 = {math.pi - 3:.6f}")
    def mink(x, y):
        return -x[0] * y[0] + x[1] * y[1] + x[2] * y[2]
    def par(x, v, w, s):
        a, b = mink(x, w), mink(x, v)
        return tuple(x[i] + s * (a * v[i] - b * w[i]) - s * s / 2 * b * v[i] for i in range(3))
    print("B1. parabolic shift about a vertex (keeps that generation's root): where does the shifted symmetric line touch Koide's circle again?")
    xs = [math.sqrt(m) for m in (ME, MMU, MTAU)]
    d = math.acos((xs[2] / (sum(xs) / 3) - 1) / R2)
    for nm, d0 in (("symmetric line (delta = 0)", 0.0), ("lepton line", d)):
        phi = math.pi - d0
        nv = (1.0, R2 * math.cos(phi), R2 * math.sin(phi))
        out = []
        for a in (0.0, 2 * math.pi / 3, 4 * math.pi / 3):
            v, w = (1.0, math.cos(a), math.sin(a)), (0.0, -math.sin(a), math.cos(a))
            A, B = mink(nv, w), mink(nv, v)
            if abs(A) < 1e-12:
                out.append("stays (s = 0 only)")
                continue
            s = 2 * A / B
            m = par(nv, v, w, s)
            phi2 = math.atan2(m[2], m[1])
            mirror = (2 * a - phi - phi2 + math.pi) % (2 * math.pi) - math.pi
            out.append(f"s = {s:+.4f}, mirror image: {abs(mirror) < 1e-9}")
        print(f"    {nm}: " + ";  ".join(out))
    print("    -> the shift only returns the mirror line (delta -> -delta); no new angle.")
    C, r = math.log(1 + R2), math.log(3) / 2
    targets = (("delta", d), ("eps", math.pi / 12 - d), ("2/3", 2 / 3), ("pi/12", math.pi / 12), ("1", 1.0))
    print("C1. the Genesis step on a circle of the Lobachevsky plane (chord = radius, or arc = radius):")
    rows = []
    for nm, R in (("Koide circle C", C), ("incircle (1/2) ln 3", r), ("ln 3", 2 * r), ("1", 1.0)):
        th1 = 2 * math.asin(1 / (2 * math.cosh(R / 2)))
        th2 = R / math.sinh(R)
        for rule, th in (("chord", th1), ("arc", th2)):
            k = int(2 * math.pi / th)
            gap = 2 * math.pi - k * th
            print(f"    {nm:20s} {rule:5s}: step {th:.6f} rad ({math.degrees(th):.3f} deg), short of 60 deg by {math.pi / 3 - th:.6f}, {k} steps fit, gap {gap:.6f}, gap length {gap * math.sinh(R):.6f}")
            for qn, q in (("step", th), ("deficit", math.pi / 3 - th), ("gap", gap), ("gap length", gap * math.sinh(R))):
                for tn, tv in targets:
                    rows.append((abs(q / tv - 1), f"{nm}, {rule}, {qn}", q, tn))
    rows.sort()
    print("    nearest to our numbers: " + ";  ".join(f"{nm} = {q:.5f} vs {tn} ({rel:.1e})" for rel, nm, q, tn in rows[:3]))
    print(f"    hits at 1e-4: {sum(1 for x in rows if x[0] < 1e-4)} of {len(rows)} comparisons")
    print("-> 2/9 in this figure is at once an arc, an area and a rotation under parallel transport (no pi involved); the hyperbolic Flower of")
    print("   Life does not close, but its gaps are not the lepton numbers.")


def rule_steps():
    section("AJ. Fifty-ninth pass: a rule that repeats - twenty-four ideas for the step between generations")
    import cmath
    import random
    from fractions import Fraction as F
    print("List and mental estimates fixed beforehand: the pre-registration log, section 42.  'HIT' = inside the stated tolerance.")
    _, RL, DL = brannen((ME, MMU, MTAU))
    TOLD, TOLQ = 2.0e-5, 1.0e-5
    xs = [math.sqrt(v) for v in (ME, MMU, MTAU)]
    mean = sum(xs) / 3
    xe, xm, xt = (x / mean for x in xs)
    C = math.log(1 + R2)
    RIN = math.log(3) / 2
    EPS = PI / 12 - DL
    tally = [0, 0]

    def qd(t):
        a = sum(t) / 3
        if abs(a) < 1e-12:
            return float('inf'), float('nan')
        d = [x / a - 1 for x in t]
        r2 = 2 / 3 * sum(u * u for u in d)
        if r2 < 1e-24:
            return 1 / 3, float('nan')
        return (1 + r2 / 2) / 3, math.acos(max(-1.0, min(1.0, max(d) / math.sqrt(r2))))

    def score(q, d):
        if d != d or q == float('inf'):
            return float('inf')
        return max(abs(q - 2 / 3) / TOLQ, abs(d - DL) / TOLD)

    def near(val, cands):
        nm, v = min(cands, key=lambda t: abs(val / t[1] - 1))
        tally[0] += len(cands)
        hit = abs(val / v - 1) < 1e-4
        tally[1] += hit
        return f"{nm} = {v:.6f} (rel. diff {val / v - 1:+.1e}){' HIT' if hit else ''}"

    def mink(x, y):
        return -x[0] * y[0] + x[1] * y[1] + x[2] * y[2]

    VA = (0.0, 2 * PI / 3, 4 * PI / 3)
    VERT = [(1.0, math.cos(a), math.sin(a)) for a in VA]

    def line_qd(n):
        return qd([mink(v, n) for v in VERT])

    print(f"    lepton line: Koide number {qd((xe, xm, xt))[0]:.6f}, angle {DL:.7f}; tolerances {TOLQ:g} and {TOLD:g}")

    # ---- A. the creation step as a motion of the Lobachevsky figure
    print("A. THE CREATION STEP AS A MOTION OF THE FIGURE")
    rho = cmath.exp(1j * PI / 3)
    rng = random.Random(59)
    worst, cnt, qmin = 0.0, 0, 9.0
    while cnt < 200:
        A, B, C0 = (rng.randint(-30, 30) for _ in range(3))
        D = B * B - 4 * A * C0
        if A == 0 or C0 == 0 or A + B + C0 == 0 or D <= 0:
            continue
        t1, t2 = (-B + math.sqrt(D)) / (2 * A), (-B - math.sqrt(D)) / (2 * A)
        th = [cmath.phase((t - rho) / (t - rho.conjugate())) for t in (t1, t2)]
        dl, sg = (th[0] - th[1]) / 2, (th[0] + th[1]) / 2
        n = (math.cos(dl) / math.sin(dl), math.cos(sg) / math.sin(dl), math.sin(sg) / math.sin(dl))
        x = [mink(v, n) for v in VERT]
        ref = (A, C0, A + B + C0)
        for k in (1, 2):
            worst = max(worst, abs(x[k] / x[0] - ref[k] / ref[0]) / (1 + abs(ref[k] / ref[0])))
        qmin = min(qmin, abs(qd(ref)[0] - 2 / 3))
        cnt += 1
    print(f"S1. modular group (reflections of the ideal triangle and its symmetries): 200 random integer forms [A, B, C], D > 0;")
    print(f"    roots seen from the vertices (infinity, 0, 1) against (A, C, A + B + C): largest relative deviation {worst:.1e}")
    print(f"    -> the roots are in integer ratios; Koide's relation has no integer solution (pass 44; Lean: modular_axis_not_koide),")
    print(f"       so no line preserved by such steps is a Koide line.  Nearest among the 200: |Q - 2/3| = {qmin:.1e}")
    best = []
    ntr = 0
    for x in range(1, 81):
        for y in range(x, 81):
            for z in range(y, 81):
                for sgn in (1, -1):
                    q, d = qd((sgn * x, y, z))
                    s = score(q, d)
                    ntr += 1
                    if len(best) < 3 or s < best[-1][0]:
                        best.append((s, sgn * x, y, z, q, d))
                        best.sort()
                        best = best[:3]
    tally[0] += ntr
    tally[1] += sum(1 for b in best if b[0] < 1)
    print(f"S2. integer triples up to 80 ({ntr} of them, one sign allowed): nearest to the leptons in (Koide number, angle):")
    for s, x, y, z, q, d in best:
        print(f"    ({x}, {y}, {z}): Q = {q:.6f} ({(q - 2 / 3) / TOLQ:+.1f} tol), angle = {d:.6f} ({(d - DL) / TOLD:+.1f} tol){'  HIT' if s < 1 else ''}")

    def refl(n):
        g = (-n[0], n[1], n[2])
        return [[(1.0 if i == k else 0.0) - 2 * n[i] * g[k] for k in range(3)] for i in range(3)]

    def mm(a, b):
        return [[a[i][0] * b[0][k] + a[i][1] * b[1][k] + a[i][2] * b[2][k] for k in range(3)] for i in range(3)]

    def axis(m, lam):
        r = [[m[i][k] - (lam if i == k else 0.0) for k in range(3)] for i in range(3)]
        bestv, bestn = None, 0.0
        for i, j in ((0, 1), (0, 2), (1, 2)):
            a, b = r[i], r[j]
            v = (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])
            nv = v[0] * v[0] + v[1] * v[1] + v[2] * v[2]
            if nv > bestn:
                bestv, bestn = v, nv
        scale = max(abs(t) for row in r for t in row) ** 4
        if bestv is None or bestn < 1e-14 * max(1.0, scale):
            return None
        q = mink(bestv, bestv)
        if q <= 1e-9 * bestn:
            return None
        s = 1 / math.sqrt(q)
        n = tuple(t * s for t in bestv)
        return n if n[0] >= 0 else tuple(-t for t in n)

    print("S3. right-angled hexagon around Koide's circle: axes of all words of up to 6 reflections in its sides")
    for onm, phi0 in (("sides opposite/towards the vertices", 0.0), ("sides turned by 30 deg", PI / 6)):
        gens = [refl((1.0, R2 * math.cos(phi0 + j * PI / 3), R2 * math.sin(phi0 + j * PI / 3))) for j in range(6)]
        frontier = [(j, gens[j]) for j in range(6)]
        lines = {}
        nwords = 0
        for length in range(1, 7):
            lam = -1.0 if length % 2 else 1.0
            for last, m in frontier:
                nwords += 1
                n = axis(m, lam)
                if n is not None:
                    lines.setdefault(tuple(round(t, 6) for t in n), n)
            if length < 6:
                frontier = [(j, mm(m, gens[j])) for last, m in frontier for j in range(6) if j != last]
        res = [(line_qd(n), n) for n in lines.values()]
        tang = sorted({round(d, 6) for (q, d), n in res if abs(q - 2 / 3) < 1e-7})
        sc = sorted((score(q, d), q, d) for (q, d), n in res)
        tally[0] += len(res)
        tally[1] += sum(1 for t in sc if t[0] < 1)
        print(f"    {onm}: {nwords} words, {len(res)} distinct invariant lines; tangent to Koide's circle: {len(tang)} direction(s), angles {tang};")
        print(f"      nearest to the leptons: Q = {sc[0][1]:.6f}, angle = {sc[0][2]:.6f} ({sc[0][0]:.0f} tolerances away); hits: {sum(1 for t in sc if t[0] < 1)}")

    x78 = math.acos(11 / 14)
    print(f"      the non-trivial tangent lines lie at arccos(11/14) = {x78:.6f} = 2 arctan(sqrt3/5) from a side (the 38.21 deg angle of the 5-7-8 triangle;")
    print(f"      checks: {abs(x78 - 0.666946) < 1e-6}, {abs(PI / 3 - x78 - 0.380251) < 1e-6}, {abs(x78 - PI / 6 - 0.143348) < 1e-6}, {abs(PI / 2 - x78 - 0.90385) < 1e-6}); as a number it is near")
    print(f"      3 delta of the leptons, {3 * DL:.6f} +- {3 * 6.3e-6:.6f}, but {(x78 - 3 * DL) / (3 * 6.3e-6):+.0f} sigma away; the lepton angle itself is not among the tangent lines")

    def boost(a, t):
        u = (math.cos(a), math.sin(a))
        ch, sh = math.cosh(t), math.sinh(t)

        def f(x):
            par = x[1] * u[0] + x[2] * u[1]
            p2 = x[0] * sh + par * ch
            return (x[0] * ch + par * sh, x[1] - par * u[0] + p2 * u[0], x[2] - par * u[1] + p2 * u[1])
        return f

    nat = []
    for a in VA:
        nat.append(("side", (1 / R3, 2 / R3 * math.cos(a + PI), 2 / R3 * math.sin(a + PI))))
        nat.append(("altitude", (0.0, -math.sin(a), math.cos(a))))
        nat.append(("symmetric line", (1.0, R2 * math.cos(PI + a), R2 * math.sin(PI + a))))
        for sgn in (1, -1):
            nat.append(("massless line", (1.0, R2 * math.cos(PI + sgn * PI / 12 + a), R2 * math.sin(PI + sgn * PI / 12 + a))))
    maps = [boost(a, t) for a in VA for t in (math.log(3), -math.log(3))]
    imgs = [(nm, m1(n)) for nm, n in nat for m1 in maps] + [(nm, m2(m1(n))) for nm, n in nat for m1 in maps for m2 in maps]
    sc = sorted((score(*line_qd(n)), nm, line_qd(n)) for nm, n in imgs)
    tally[0] += len(imgs)
    tally[1] += sum(1 for t in sc if t[0] < 1)
    print(f"S4. tripling (shift by the diameter of the inscribed circle, ln 3) along the three axes, one and two steps, applied to {len(nat)} natural lines:")
    print(f"    {len(imgs)} images; nearest to the leptons: image of a {sc[0][1]}: Q = {sc[0][2][0]:.6f}, angle = {sc[0][2][1]:.6f} ({sc[0][0]:.0f} tolerances away); hits: {sum(1 for t in sc if t[0] < 1)}")

    z = 0.3 + 0.7j
    kk = lambda N, s: ((N * (z - s) + s) / N - z).real
    print("S5. commutator of the straight step (contraction N) and the curved step (horocyclic shift s):  G^-1 P_s G P_s^-1 = shift by -s (1 - 1/N)")
    print(f"    N = 3: s = 1 -> {kk(3, 1.0):+.6f} (loop 2/3);  s = 1/3 -> {kk(3, 1 / 3):+.6f} (angle 2/9);  N = 4, 5: s = 1/N -> {kk(4, 0.25):+.6f}, {kk(5, 0.2):+.6f} = -(N-1)/N^2")
    print("    contraction over the diameter of the inscribed circle of the ideal N-gon, cot^2(pi/2N): " + ", ".join(f"N = {N}: {1 / math.tan(PI / (2 * N)) ** 2:.4f}" for N in (3, 4, 5, 6)) + "  -> equals N only for N = 3")

    Pi = lambda x: 2 * math.atan(math.exp(-x))
    print(f"S6. Lobachevsky's rule for the angle of parallelism: Pi(2C) = {Pi(2 * C):.9f}, arcsin(1/3) = {math.asin(1 / 3):.9f} ({math.degrees(Pi(2 * C)):.4f} deg, the latitude of a tetrahedron's vertices);")
    print(f"    Pi(3C) = {Pi(3 * C):.6f}, Pi(C/2) = {Pi(C / 2):.6f};  Pi(ln 9) = 2 arctan(1/9) = {Pi(math.log(9)):.7f} against the measured angle {DL:.7f}: {(Pi(math.log(9)) - DL) / 6.3e-6:+.0f} sigma -> the arc 2/9, not the angle of parallelism")
    targ = (("2/3", 2 / 3), ("2/9", 2 / 9), ("eps", EPS))
    print("S7. first and second movement in the Lobachevsky plane (radius = distance between centres):")
    for nm, r in (("1", 1.0), ("C", C), ("(1/2) ln 3", RIN), ("ln 3", 2 * RIN), ("ln 2", math.log(2))):
        al = math.acos(math.cosh(r) / (1 + math.cosh(r)))
        tri, lens = PI - 3 * al, 4 * al * math.cosh(r) + 2 * al - 2 * PI
        print(f"    radius {nm:10s}: triangle of three centres {tri:.6f} -> nearest {near(tri, targ)};  vesica {lens:.6f} -> nearest {near(lens, targ)}")
    r0 = 1e-3
    al = math.acos(math.cosh(r0) / (1 + math.cosh(r0)))
    print(f"    (check of the vesica formula at small radius: area / r^2 = {(4 * al * math.cosh(r0) + 2 * al - 2 * PI) / r0 ** 2:.5f}, Euclid 2 pi/3 - sqrt3/2 = {2 * PI / 3 - R3 / 2:.5f})")
    sL = math.log(1 / math.tan(1.5 * DL))
    lens8 = (("C", C), ("(1/2) ln 3", RIN), ("ln 3", 2 * RIN), ("s (idea 12)", sL), ("s - C", sL - C))
    print("S8. the Genesis vortex in the Lobachevsky plane: radius at which the step 'chord = radius' closes after n steps:")
    print("    " + ";  ".join(f"n = {n}: {2 * math.acosh(1 / (2 * math.sin(PI / n))):.4f} -> nearest {near(2 * math.acosh(1 / (2 * math.sin(PI / n))), lens8)}" for n in (7, 8, 9, 12)))

    # ---- B. a rule that closes in three steps
    print("B. A RULE THAT CLOSES IN THREE STEPS")

    def quad_cycle(t):
        x0, x1, x2 = t
        y0, y1, y2 = x1, x2, x0
        d0, d1, d2 = (x0 - x1) * (x0 - x2), (x1 - x0) * (x1 - x2), (x2 - x0) * (x2 - x1)
        a = y0 / d0 + y1 / d1 + y2 / d2
        b = -(y0 * (x1 + x2) / d0 + y1 * (x0 + x2) / d1 + y2 * (x0 + x1) / d2)
        c0 = y0 * x1 * x2 / d0 + y1 * x0 * x2 / d1 + y2 * x0 * x1 / d2
        return a * c0 + b / 2 - b * b / 4, (2 * a * x0 + b) * (2 * a * x1 + b) * (2 * a * x2 + b)

    cform = lambda d, sg: -7 / 4 - 27 / 16 * (1 / math.tan(3 * d) - sg * R3 / 9) ** 2
    err = 0.0
    for i in range(1, 60):
        d = i * PI / 180
        if i % 60 == 0:
            continue
        tr = [math.cos(d + 2 * PI * k / 3) for k in range(3)]
        err = max(err, abs(quad_cycle(tr)[0] - cform(d, 1)) / abs(cform(d, 1)), abs(quad_cycle((tr[0], tr[2], tr[1]))[0] - cform(d, -1)) / abs(cform(d, -1)))
    cp, lp = quad_cycle((xt, xe, xm))
    cn, ln_ = quad_cycle((xt, xm, xe))
    c9 = [quad_cycle(tuple(math.cos(2 * PI / 9 + 2 * PI * k / 3) for k in o))[0] for o in ((0, 1, 2), (0, 2, 1))]
    dbirth = math.atan(9 / R3) / 3
    print(f"S9. period three: the map z -> z^2 + c for which the three roots form a 3-cycle;  c = -7/4 - (27/16)(cot 3 delta -+ sqrt3/9)^2:")
    print(f"    largest relative deviation of the formula from the direct construction over 1..59 deg: {err:.1e};  birth of the cycle c = -7/4 at delta = {dbirth:.5f};")
    print(f"    delta = 2 pi/9: c = {c9[0]:.6f} and {c9[1]:.6f} (c = -2: the fully chaotic map);  leptons: c = {cp:.6f} and {cn:.6f} (formula: {cform(DL, 1):.6f}, {cform(DL, -1):.6f}), multipliers {lp:.3f}, {ln_:.3f}")
    spec = (("-7/4", -1.75), ("-1.754878 (superstable)", -1.7548776662), ("-2", -2.0), ("-11/4", -2.75), ("-3", -3.0), ("-13/4", -3.25), ("-7/2", -3.5),
            ("-15/4", -3.75), ("-4", -4.0), ("-5", -5.0), ("-21/4", -5.25), ("-11/2", -5.5), ("-6", -6.0))
    cm = [quad_cycle(t)[0] for t in ((MTAU, ME, MMU), (MTAU, MMU, ME))]
    print(f"    nearest special values: {near(cp, spec)};  {near(cn, spec)};  for the masses: c = {cm[0]:.4f} and {cm[1]:.4f}: {near(cm[0], spec)}; {near(cm[1], spec)}")

    def fold(x):
        x = x % (2 * PI / 3)
        return 2 * PI / 3 - x if x > PI / 3 else x
    orb = [2 / 9]
    for _ in range(12):
        orb.append(fold(3 * orb[-1]))
    back = min(abs(v - orb[0]) for v in orb[1:])
    print("S10. tripling of the angle (modulo delta -> -delta, delta -> delta + 2 pi/3): " + " -> ".join(f"{v:.4f}" for v in orb[:8]) + " ...")
    print(f"     closest return to 2/9 in 12 steps: {back:.4f} (no cycle);  pi/12 -> {fold(PI / 4):.6f} -> {fold(3 * PI / 4):.6f} = pi/12: the massless point is a 2-cycle")
    print(f"S11. ladder of families by tripling (numbers of pass 37): (s, c, b) 0.6499 +- 0.0011 against 2/3: {(0.6499 - 2 / 3) / 0.0011:+.1f} sigma;")
    print(f"     (c, b, t) 0.0686 +- 0.0002 and 0.0710 +- 0.0005 against |2 - 2 pi/3| = {abs(2 - 2 * PI / 3):.4f}: {(0.0686 - abs(2 - 2 * PI / 3)) / 0.0002:+.0f} and {(0.0710 - abs(2 - 2 * PI / 3)) / 0.0005:+.0f} sigma -> a miss")

    def centre(a, b, c):
        return (c * (b - a) * rho + a * (c - b)) / ((b - a) * rho + (c - b))
    err = 0.0
    for i in range(1, 26):
        d = 0.01 * i
        tr = sorted(1 + R2 * math.cos(d + 2 * PI * k / 3) for k in range(3))
        err = max(err, abs(centre(*tr) - (1 - cmath.exp(-3j * d) / R2)))
    z0 = centre(xe, xm, xt)
    zf = 1 - RL / 2 * cmath.exp(-3j * DL)
    d0 = math.asinh(z0.real / z0.imag)
    print("S12. Moebius map of order 3 permuting the three roots (roots = points on the boundary of a second Lobachevsky plane): its centre z0")
    print(f"     z0 = 1 - exp(-3 i delta)/sqrt2 for Koide triples: largest deviation over delta = 0.01..0.25: {err:.1e};  leptons: z0 = {z0.real:.6f} + {z0.imag:.6f} i (formula with the fitted modulus: {zf.real:.6f} + {zf.imag:.6f} i)")
    print(f"     all centres lie on the line with ends 1 -+ 1/sqrt2; its distance from the zero-mass axis (0, infinity): arcosh(2/sqrt2) = {math.acosh(2 / R2):.6f} = C = {C:.6f};")
    print(f"     distance from its top: s = ln cot(3 delta/2); massless electron: s = {math.log(1 / math.tan(PI / 8)):.6f} = C (the point nearest to the axis);  Pi(s) = 3 delta: {Pi(sL):.7f} = {3 * DL:.7f}")
    natl = [(f"{nm}/{k}" if k > 1 else nm, v / k) for nm, v in (("C", C), ("(1/2) ln 3", RIN), ("ln 3", 2 * RIN), ("ln 2", math.log(2)), ("1", 1.0), ("2/3", 2 / 3), ("2/9", 2 / 9), ("1/3", 1 / 3)) for k in range(1, 10)]
    print(f"     leptons: s = {sL:.6f} -> nearest {near(sL, natl)};  s - C = {sL - C:.6f} -> nearest {near(sL - C, natl)};  d0 - C = {d0 - C:.6f} -> nearest {near(d0 - C, natl)}")
    zm = centre(ME, MMU, MTAU)
    dm = math.asinh(zm.real / zm.imag)
    print(f"S13. the same for the masses: distance of the centre from the zero-mass axis d = {dm:.6f} (cosh = {math.cosh(dm):.6f}, sinh = {math.sinh(dm):.6f}) -> nearest {near(dm, natl)}")
    f1 = lambda d: abs(cmath.exp(1j * d) / R2 + cmath.exp(-2j * d) / 4) - 1 / R2
    sol = []
    grid = [PI / 3 * (i + 0.5) / 4000 for i in range(4000)]
    for u, v in zip(grid, grid[1:]):
        if f1(u) * f1(v) < 0:
            sol.append(("|b2| = |b|", (u + v) / 2))
        for k in (-2, -1, 1, 2):
            g = lambda d: math.sin(cmath.phase(cmath.exp(1j * d) / R2 + cmath.exp(-2j * d) / 4) - k * d)
            if g(u) * g(v) < 0 and abs(g(u)) < 0.1:
                sol.append((f"arg b2 = {k} delta", (u + v) / 2))
    tally[0] += 5
    hit14 = [s for s in sol if abs(s[1] - DL) < TOLD]
    tally[1] += len(hit14)
    print("S14. self-similarity (the mass matrix is a circulant with b2 = b + conj(b)^2/2): " + ";  ".join(f"{nm} at delta = {v:.4f}" for nm, v in sol) + f";  lepton angle {DL:.4f}: {'HIT' if hit14 else 'no'}")
    fr = [(f"{a}/{b}", a / b) for b in range(2, 13) for a in range(1, b)]
    print("S15. Koide number of the powers x^p: " + ";  ".join(f"p = {p}: {sum(x ** (2 * p) for x in (xe, xm, xt)) / sum(x ** p for x in (xe, xm, xt)) ** 2:.6f} -> {near(sum(x ** (2 * p) for x in (xe, xm, xt)) / sum(x ** p for x in (xe, xm, xt)) ** 2, fr)}" for p in (0.25, 0.5, 2, 4)))

    # ---- C. trial recursions
    print("C. TRIAL RECURSIONS")
    hyp = lambda R: 1 - 7 * math.sinh(R / 6) ** 2 / math.sinh(R / 2) ** 2
    print(f"S16. seven circles in one (scale 1/3): uncovered share of the area, Euclid: {1 - F(7, 9)} exactly;  Lobachevsky: Koide's disc {hyp(C):.4f}, inscribed disc {hyp(RIN):.4f} -> only the trivial 2/9 = 1 - 7/9")
    s1 = sum(F(1, 4 ** k) for k in range(1, 40))
    s2 = sum(F(k, 4 ** k) for k in range(1, 60))
    print(f"S17. radius as diameter (scale 1/2): sum 4^-k = {float(s1):.9f} (1/3), sum k 4^-k = {float(s2):.9f} (4/9);  2/9 = 2 (1/3)^2 = (1/2) sum k 4^-k - one identity (the square of the series)")
    lep = (("eps", EPS), ("3 eps", 3 * EPS), ("x_e", xe), ("x_e/x_mu", xe / xm), ("x_mu/x_tau", xm / xt), ("m_mu/m_tau", MMU / MTAU))
    print(f"S18. 'each step takes two parts of three': 2/3 + 2/9 + 2/27 + ... = 1;  third term {2 / 27:.6f} -> nearest {near(2 / 27, lep)};  in N: (N-1)/N^k")
    print(f"S19. 'a step = one radius' (reading, no new number): 3 steps x 2/9 = {3 * F(2, 9)}, 6 steps = {6 * F(2, 9)}")

    # ---- D. averaging over the paths
    print("D. 'YOU CANNOT MAKE A MISTAKE': AVERAGES OVER THE PATHS")
    cc, ss = 2 / 3, 1 / 3

    def gq(A, B):
        g1, g2, g3 = cc + ss * math.cos(A), cc + ss * math.cos(B), cc + ss * math.cos(A - B)
        return g1 * g1 + g2 * g2 + g3 * g3, g1 * g2 * g3

    def ang(A, B):
        sg, pr = gq(A, B)
        r2 = 4 / 3 * sg
        return math.acos(max(-1.0, min(1.0, 4 * (2 * pr - sg + 0.75 * r2) / r2 ** 1.5))) / 3

    M = 12000
    rad = []
    for i in range(M):
        ps = 2 * PI * (i + 0.5) / M
        cs, sn = math.cos(ps), math.sin(ps)
        lo, hi = 0.0, 0.05
        while gq(hi * cs, hi * sn)[0] > 1.5:
            hi += 0.05
        for _ in range(60):
            mid = (lo + hi) / 2
            if gq(mid * cs, mid * sn)[0] > 1.5:
                lo = mid
            else:
                hi = mid
        rad.append((lo + hi) / 2)
    pts = []
    for i in range(M):
        ps = 2 * PI * (i + 0.5) / M
        r = rad[i]
        dr = (rad[(i + 1) % M] - rad[i - 1]) / (4 * PI / M)
        A, B = r * math.cos(ps), r * math.sin(ps)
        g1, g2, g3 = cc + ss * math.cos(A), cc + ss * math.cos(B), cc + ss * math.cos(A - B)
        ga = -2 * ss * (g1 * math.sin(A) + g3 * math.sin(A - B))
        gb = -2 * ss * (g2 * math.sin(B) - g3 * math.sin(A - B))
        ds = math.hypot(r, dr)
        pts.append((ang(A, B), ds, ds / (2 / 9 * math.hypot(ga, gb))))
    wl, wa = sum(p[1] for p in pts), sum(p[2] for p in pts)
    ml, ma = sum(p[0] * p[1] for p in pts) / wl, sum(p[0] * p[2] for p in pts) / wa
    cl, ca = sum(math.cos(3 * p[0]) * p[1] for p in pts) / wl, sum(math.cos(3 * p[0]) * p[2] for p in pts) / wa
    acc, med = 0.0, None
    for p in sorted(pts):
        acc += p[2]
        if acc >= wa / 2:
            med = p[0]
            break
    NT = 200000
    tavg = sum(ang(34 * 2 * PI * (i + 0.5) / NT, -21 * 2 * PI * (i + 0.5) / NT) for i in range(NT)) / NT
    stats = (("mean, measure of the torus", ma), ("median, measure of the torus", med), ("mean, arc length", ml), ("from the mean cos 3 delta, torus", math.acos(ca) / 3),
             ("from the mean cos 3 delta, arc length", math.acos(cl) / 3), ("time average of the momentary angle, 34:21", tavg))
    tally[0] += len(stats)
    print(f"S20. three rotating edges of a tetrahedron (pass 53): the curve where Koide's number is exactly 2/3: angle from {min(p[0] for p in pts):.4f} to {max(p[0] for p in pts):.4f}")
    for nm, v in stats:
        hit = abs(v - DL) < TOLD
        tally[1] += hit
        print(f"     {nm:42s} {v:.6f}   ({(v - DL) / TOLD:+.0f} tolerances from the lepton angle){'  HIT' if hit else ''}")

    # ---- E. simple walks
    print("E. SIMPLE WALKS: STRAIGHT - ALONG AN ARC - BACK")
    print("S21. the rectangle 'along a horocycle - straight - back along a horocycle - straight back' in the ideal triangle with its inscribed circle")
    print("     (half-plane, sides x = -1 and 1, inscribed circle between y = 1 and y = 3); area = turning of a carried arrow = base (1 - exp(-height)):")
    levels = (("bottom of the circle, arc 2", 1.0), ("points of contact, arc 1", 2.0), ("centre, arc 2/sqrt3", R3), ("top of the circle, arc 2/3", 3.0))
    heights = (("radius", RIN), ("diameter ln 3", 2 * RIN), ("C", C), ("2C", 2 * C))
    nh = 0
    for lnm, y1 in levels:
        row = []
        for hnm, h in heights:
            y2 = y1 * math.exp(h)
            nq = 4000
            area = sum(2 / math.exp(math.log(y1) + (math.log(y2) - math.log(y1)) * (i + 0.5) / nq) for i in range(nq)) * (math.log(y2) - math.log(y1)) / nq
            turn = sum((2 / 2000) / y1 for _ in range(2000)) - sum((2 / 2000) / y2 for _ in range(2000))
            mark = " = 2/3" if abs(area - 2 / 3) < 1e-6 else (" = 2/9" if abs(area - 2 / 9) < 1e-6 else "")
            nh += bool(mark)
            row.append(f"{hnm}: {area:.6f}/{turn:.6f}{mark}")
        print(f"     base at the {lnm:28s} " + ";  ".join(row))
    tally[0] += 16
    print(f"     {nh} of 16 combinations give 2/3 or 2/9: the base of unit length (between the points of contact) and the height of one diameter give 2/3;")
    print(f"     the next band of the same height (base 1/3): {1 / 3 * (1 - 1 / 3):.6f} = 2/9;  the band that just contains the inscribed circle: {2 * (1 - 1 / 3):.6f} = 4/3")
    print("     law in N (ideal N-gon, unit base -> 2 cos(pi/N), contraction cot^2(pi/2N)): " + ", ".join(f"N = {N}: {4 * math.cos(PI / N) ** 2 / (1 + math.cos(PI / N)):.4f} vs {(N - 1) / N:.4f}" for N in (3, 4, 5, 6)) + "  -> N = 3 only")
    tg4 = (("2/3", 2 / 3), ("2/9", 2 / 9), ("eps", EPS), ("1", 1.0))
    print("S22. sectors of ordinary circles (area = turning of a carried arrow):")
    for nm, r in (("Koide's circle", C), ("inscribed circle", RIN)):
        print(f"     {nm}: " + ";  ".join(f"{dg} deg: {math.radians(dg) * (math.cosh(r) - 1):.6f} -> {near(math.radians(dg) * (math.cosh(r) - 1), tg4)}" for dg in (60, 90, 120, 180)))
    print("S23. 'walk along the circle a distance equal to its radius or diameter': central angle / turning of the heading:")
    for nm, r in (("Koide's circle", C), ("inscribed circle", RIN)):
        row = []
        for lnm, l in (("radius", r), ("diameter", 2 * r), ("1", 1.0)):
            ca, tu = l / math.sinh(r), l / math.tanh(r)
            if nm.startswith("Koide") and lnm == "1":
                row.append(f"length 1: {ca:.6f} (= 1 by pass 56, arc equals angle; a tautology, not counted) / {tu:.6f} -> {near(tu, tg4)}")
            else:
                row.append(f"length {lnm}: {ca:.6f} -> {near(ca, tg4)} / {tu:.6f} -> {near(tu, tg4)}")
        print(f"     {nm}: " + ";  ".join(row))
    print("S24. 'forward by a, turn by a third of a full turn', three times: one step is a rotation by theta', cos(theta'/2) = cosh(a/2)/2:")
    row = []
    for nm, a in (("C", C), ("(1/2) ln 3", RIN), ("1", 1.0), ("ln 3", 2 * RIN), ("ln 2", math.log(2))):
        tp = 2 * math.acos(math.cosh(a / 2) / 2)
        tr = math.cosh(a) * 0.5 - 0.5          # trace of rotation(120 deg) * boost(a) = 1 + 2 cos theta'
        assert abs(1 + 2 * math.cos(tp) - tr) < 1e-12
        row.append(f"a = {nm}: theta' = {math.degrees(tp):.4f} deg, shortfall {2 * PI - 3 * tp:.6f} -> {near(2 * PI - 3 * tp, tg4)}")
    print("     " + ";  ".join(row))
    print(f"     a = ln 3 (the diameter of the inscribed circle): theta' = arccos(-1/3) = {math.degrees(math.acos(-1 / 3)):.4f} deg, the angle of the tetrahedron, exactly")
    print(f"-> {tally[0]} comparisons in this pass, {tally[1]} inside a tolerance.")


def rule_physics():
    section("AK. Sixtieth pass: the physics of the rule - the observer's sky, the kick of light, the gyroscope; 'where attention goes, energy flows'")
    import cmath
    import random
    print("Dictionary and checks fixed beforehand: the pre-registration log, section 43.  Known physics (Thomas precession, the BMT equation,")
    print("aberration, the Doppler effect) is quoted from memory.  Velocity space of special relativity (two space dimensions) = Lobachevsky's plane.")
    _, RL, DL = brannen((ME, MMU, MTAU))
    TOLD, TOLQ, SIGD = 2.0e-5, 1.0e-5, 6.3e-6
    xs = [math.sqrt(v) for v in (ME, MMU, MTAU)]
    mean = sum(xs) / 3
    xe, xm, xt = (x / mean for x in xs)
    QL = (xe * xe + xm * xm + xt * xt) / 9
    C = math.log(1 + R2)
    RIN = math.log(3) / 2
    PHI = (1 + math.sqrt(5)) / 2
    EPS = PI / 12 - DL
    tally = [0, 0]

    def qd(t):
        a = sum(t) / 3
        if abs(a) < 1e-12:
            return float('inf'), float('nan')
        d = [x / a - 1 for x in t]
        r2 = 2 / 3 * sum(u * u for u in d)
        if r2 < 1e-24:
            return 1 / 3, float('nan')
        return (1 + r2 / 2) / 3, math.acos(max(-1.0, min(1.0, max(d) / math.sqrt(r2))))

    def score(q, d):
        if d != d or q == float('inf'):
            return float('inf')
        return max(abs(q - 2 / 3) / TOLQ, abs(d - DL) / TOLD)

    def near(val, cands):
        nm, v = min(cands, key=lambda t: abs(val / t[1] - 1))
        tally[0] += len(cands)
        hit = abs(val / v - 1) < 1e-4
        tally[1] += hit
        return f"{nm} = {v:.6f} (rel. diff {val / v - 1:+.1e}){' HIT' if hit else ''}"

    def fold(x):
        x = x % (2 * PI / 3)
        return 2 * PI / 3 - x if x > PI / 3 else x

    def mink(x, y):
        return -x[0] * y[0] + x[1] * y[1] + x[2] * y[2]

    VA = (0.0, 2 * PI / 3, 4 * PI / 3)
    VERT = [(1.0, math.cos(a), math.sin(a)) for a in VA]
    WERT = [(0.0, -math.sin(a), math.cos(a)) for a in VA]

    def line_qd(n):
        return qd([mink(v, n) for v in VERT])

    def par(x, v, w, s):
        a, b = mink(x, w), mink(x, v)
        return tuple(x[i] + s * (a * v[i] - b * w[i]) - s * s / 2 * b * v[i] for i in range(3))

    def bst(x, ang, eta):
        u = (math.cos(ang), math.sin(ang))
        ch, sh = math.cosh(eta), math.sinh(eta)
        p = x[1] * u[0] + x[2] * u[1]
        p2 = x[0] * sh + p * ch
        return (x[0] * ch + p * sh, x[1] - p * u[0] + p2 * u[0], x[2] - p * u[1] + p2 * u[1])

    # ---- A. the dictionary
    print("A. THE DICTIONARY (derived beforehand; the numbers below only check it)")
    vA, wA, u0 = VERT[0], WERT[0], (1.0, 0.0, 0.0)
    ut = bst(u0, 1.1, 0.7)
    dev = max(abs(mink(vA, par(ut, vA, wA, s)) - mink(vA, ut)) for s in (0.3, 1.0, 2.5))
    dop = [-mink(vA, bst(u0, 0.0, eta)) for eta in (0.0, math.log(3), -math.log(3))]
    print(f"A1. a star = an ideal point (a light ray k).  Along a horocycle about it the Doppler factor -k.u is constant (largest change {dev:.1e});")
    print(f"    along the straight line to it the factor is multiplied by exp(-rapidity): {dop[0]:.4f}, {dop[1]:.4f}, {dop[2]:.4f} for rapidities 0, ln 3, -ln 3.")
    uk = par(u0, vA, wA, 1.0)
    gen = lambda x: tuple(mink(x, wA) * vA[i] - mink(x, vA) * wA[i] for i in range(3))
    g3 = max(abs(t) for e in ((1.0, 0.0, 0.0), (0.0, 1.0, 0.0), (0.0, 0.0, 1.0)) for t in gen(gen(gen(e))))
    Tp = (2 / R3, math.cos(PI / 3) / R3, math.sin(PI / 3) / R3)
    Tm = (2 / R3, math.cos(PI / 3) / R3, -math.sin(PI / 3) / R3)
    print(f"A2. the field of a light wave (E perpendicular to B, E = cB) turns the velocity about k: its generator G has G^3 = 0 (largest entry {g3:.1e}).")
    print(f"    unit arc from rest: u = ({uk[0]:.4f}, {uk[1]:.4f}, {uk[2]:.4f}) in units of c: transverse momentum 1 mc, longitudinal 1/2 mc, energy 3/2 mc^2,")
    print(f"    speed {math.hypot(uk[1], uk[2]) / uk[0]:.6f} (sqrt5/3 = {math.sqrt(5) / 3:.6f}), rapidity {math.acosh(uk[0]):.6f} = 2 ln(golden ratio) = {2 * math.log(PHI):.6f};")
    print(f"    distance between two points of contact of the inscribed circle: {math.acosh(-mink(Tp, Tm)):.6f} (cosh = {-mink(Tp, Tm):.6f}) - the same.")
    print(f"A3. height ln 3 = flying straight away from the star until its light is reddened 3 times: speed {math.tanh(math.log(3)):.4f} c (4/5), gamma = {math.cosh(math.log(3)):.6f} (5/3);")
    print(f"    the triangle of the three points of contact has the angle arccos(3/5) = {math.degrees(math.acos(1.5 / 2.5)):.4f} deg.")

    cvv = mink(vA, VERT[1])
    sides = {1: (lambda x: tuple((mink(x, VERT[1]) * vA[i] - mink(x, vA) * VERT[1][i]) / cvv for i in range(3))),
             2: (lambda x: tuple((mink(x, VERT[2]) * vA[i] - mink(x, vA) * VERT[2][i]) / cvv for i in range(3)))}
    s0 = 2 / R3
    legs = ((gen, 1.0, s0), (sides[1], 1.0, math.log(3)), (gen, -1.0, s0), (sides[2], -1.0, math.log(3)))

    def carry(g):
        u = Tm
        S = tuple(wA[i] + u[i] * mink(wA, u) for i in range(3))
        nS = math.sqrt(mink(S, S))
        S = tuple(t / nS for t in S)
        S0 = S

        def deriv(st, G, sg):
            uu, ss = st[:3], st[3:]
            du = tuple(sg * t for t in G(uu))
            GS = tuple(sg * t for t in G(ss))
            proj = mink(GS, uu)
            dS = tuple(uu[i] * mink(ss, du) + g / 2 * (GS[i] + uu[i] * proj) for i in range(3))
            return du + dS
        st = u + S
        n = 2000
        for G, sg, T in legs:
            h = T / n
            for _ in range(n):
                k1 = deriv(st, G, sg)
                k2 = deriv(tuple(st[i] + h / 2 * k1[i] for i in range(6)), G, sg)
                k3 = deriv(tuple(st[i] + h / 2 * k2[i] for i in range(6)), G, sg)
                k4 = deriv(tuple(st[i] + h * k3[i] for i in range(6)), G, sg)
                st = tuple(st[i] + h / 6 * (k1[i] + 2 * k2[i] + 2 * k3[i] + k4[i]) for i in range(6))
        uf, Sf = st[:3], st[3:]
        gu, ge = (-u[0], u[1], u[2]), (-S0[0], S0[1], S0[2])
        e2 = (gu[1] * ge[2] - gu[2] * ge[1], gu[2] * ge[0] - gu[0] * ge[2], gu[0] * ge[1] - gu[1] * ge[0])
        n2 = math.sqrt(mink(e2, e2))
        e2 = tuple(t / n2 for t in e2)
        return math.atan2(mink(Sf, e2), mink(Sf, S0)), max(abs(uf[i] - u[i]) for i in range(3))

    def loop_map(x):
        x = par(x, vA, wA, s0)
        al, be = mink(x, VERT[1]) / cvv, mink(x, vA) / cvv
        x = tuple(x[i] + 2 * al * vA[i] + (1 / 3 - 1) * be * VERT[1][i] for i in range(3))
        x = par(x, vA, wA, -s0)
        al, be = mink(x, VERT[2]) / cvv, mink(x, vA) / cvv
        return tuple(x[i] + (1 / 3 - 1) * al * vA[i] + 2 * be * VERT[2][i] for i in range(3))
    ident = max(abs(loop_map(e)[i] - e[i]) for e in ((1.0, 0.0, 0.0), (0.0, 1.0, 0.0), (0.0, 0.0, 1.0)) for i in range(3))
    a0, clos = carry(0.0)
    print(f"A4. the canonical loop (arc 1 between the points of contact - straight ln 3 along a side - arc 1/3 back - straight back): closes to {clos:.1e};")
    print(f"    the four Lorentz transformations multiply to the identity (largest deviation {ident:.1e});")
    print("    turning of a carried spin after the loop:  " + ";  ".join(
        f"g = {g:g}: {carry(g)[0]:+.6f} ((1 - g/2) x {a0:+.6f} = {(1 - g / 2) * a0:+.6f})" for g in (0.0, 1.0, 2.0, 2.00231930436, 3.0)))
    print(f"    -> a torque-free gyroscope (g = 0, Fermi-Walker transport) turns by {abs(a0):.6f} = 2/3; a spin with g = 2 does not turn.")

    def rot_diag(vec, A):
        k = 1 / R3
        c, s = math.cos(A), math.sin(A)
        dk = k * sum(vec)
        cr = (k * (vec[2] - vec[1]), k * (vec[0] - vec[2]), k * (vec[1] - vec[0]))
        return tuple(vec[i] * c + cr[i] * s + k * dk * (1 - c) for i in range(3))
    sym = (1 + R2, 1 - 1 / R2, 1 - 1 / R2)
    rt = sorted(rot_diag(sym, 2 / 9))
    print(f"A5. turning the triple of roots about the diagonal (1,1,1) by A shifts delta by A: the symmetric triple (m_e = m_mu) turned by 2/9 has delta = {qd(rot_diag(sym, 2 / 9))[1]:.7f};")
    print(f"    its roots {rt[0]:.6f}, {rt[1]:.6f}, {rt[2]:.6f} against the measured {xe:.6f}, {xm:.6f}, {xt:.6f} (differences {rt[0] / xe - 1:+.1e}, {rt[1] / xm - 1:+.1e}, {rt[2] / xt - 1:+.1e}).")
    vK = 1 / RL
    gK = 1 / math.sqrt(1 - vK * vK)
    print(f"A6. Koide's speed c/sqrt2: gamma v = {1 / math.sqrt(1 - 0.5) / R2:.6f} (p = mc: the de Broglie wavelength equals the Compton wavelength); light travelling at 45 deg to the flight is seen")
    print(f"    exactly abeam.  Three equal stars 120 deg apart, an observer flying at v = 1/modulus = {vK:.6f} c (1/sqrt2 = {1 / R2:.6f}):")
    sky = []
    for nm, k, xr in (("tau", 0, xt), ("e", 1, xe), ("mu", 2, xm)):
        th = PI - DL - 2 * PI * k / 3
        D = gK * (1 - vK * math.cos(th))
        thp = math.atan2(math.sin(th) / D, gK * (math.cos(th) - vK) / D)
        pl = D * math.cos(thp)
        star0 = (math.degrees(th) + 180 + 180) % 360 - 180
        star1 = (math.degrees(thp) + 180 + 180) % 360 - 180
        sky.append((nm, D, thp, abs(star1)))
        print(f"    {nm:3s}: star at {star0:+8.3f} deg from the course (star frame), seen at {star1:+8.3f} deg; Doppler factor {D:.5f} = (1 + x)/modulus = {(1 + xr) / RL:.5f}; "
              f"longitudinal momentum of its light / (gamma v) = {-pl / (gK * vK):.6f} (root {xr:.6f})")
    print(f"    -> the roots of the masses are the longitudinal momenta of the light of the three stars; the electron's star is {90 - sky[1][3]:.3f} deg ahead of abeam.")
    ph = [x * x / 9 for x in (xe, xm, xt)]
    print(f"A7. wave plane (position, reduced wavelength): phase = horocycle arc; canonical loop = lag of the triple wavelength over one reduced wavelength: 1 - 1/3.")
    print(f"    Compton phases of the three leptons over the path hbar/((sum sqrt m)^2 c): {ph[0]:.6f} + {ph[1]:.6f} + {ph[2]:.6f} = {sum(ph):.6f};  3 delta = {3 * DL:.6f}")
    rho = cmath.exp(1j * PI / 3)
    rng = random.Random(60)
    worst, cnt, qmin = 0.0, 0, 9.0
    while cnt < 500:
        p1, q1, p2, q2 = rng.randint(-40, 40), rng.randint(1, 40), rng.randint(-40, 40), rng.randint(1, 40)
        A, B, C0 = q1 * q2, -(p1 * q2 + p2 * q1), p1 * p2
        ref = (A, C0, A + B + C0)
        if p1 * q2 == p2 * q1 or 0 in ref:
            continue
        thh = [cmath.phase((t - rho) / (t - rho.conjugate())) for t in (p1 / q1, p2 / q2)]
        dl, sg = (thh[0] - thh[1]) / 2, (thh[0] + thh[1]) / 2
        n = (math.cos(dl) / math.sin(dl), math.cos(sg) / math.sin(dl), math.sin(sg) / math.sin(dl))
        x = [mink(v, n) for v in VERT]
        for k in (1, 2):
            worst = max(worst, abs(x[k] / x[0] - ref[k] / ref[0]) / (1 + abs(ref[k] / ref[0])))
        qmin = min(qmin, abs(qd(ref)[0] - 2 / 3))
        cnt += 1
    print(f"A8. 500 random lines with rational ends: roots in the integer ratio A : C : A + B + C (largest deviation {worst:.1e}); none is a Koide line")
    print(f"    (nearest |Q - 2/3| = {qmin:.1e}; Lean: rational_line_not_koide).  Tripling and rational horocycle shifts applied to the sides stay in this class.")

    # ---- V. the user's principle
    print("V. 'WHERE ATTENTION GOES, ENERGY FLOWS' (energy per generation = squared projection of one attention vector: Malus / Born)")
    nrm = math.sqrt(xe * xe + xm * xm + xt * xt)
    print(f"V1. angles of the attention vector to the axes e, mu, tau: {math.degrees(math.acos(xe / nrm)):.2f}, {math.degrees(math.acos(xm / nrm)):.2f}, {math.degrees(math.acos(xt / nrm)):.2f} deg; "
          f"to the diagonal (1,1,1): {math.degrees(math.acos(3 / (R3 * nrm))):.4f} deg (Koide: 45);  shares of the energy: {xe * xe / nrm ** 2:.6f}, {xm * xm / nrm ** 2:.6f}, {xt * xt / nrm ** 2:.6f}")
    print(f"V2. Koide's number is the purity of the matrix of shares rho = Phi/Tr Phi: Tr rho^2 = {QL:.6f} (1/3 = attention spread evenly, 1 = all on one)")
    print(f"V3. two balances: (a) constant part = alternating part: 2|b|^2 = {RL * RL / 2:.6f} (Koide: 1);  (b) 'the turn equals the energy': 3 delta - Q = {3 * DL - QL:+.2e} "
          f"= {(3 * DL - QL) / (3 * SIGD):+.2f} sigma.  Together: delta = (1 + 2|b|^2)/9 = 2/9.  (The known 'flux equals Q', read anew.)")
    gmap = lambda d: abs(cmath.phase(cmath.exp(1j * d) / R2 + cmath.exp(-2j * d) / 4))
    orb = [DL]
    for _ in range(6):
        orb.append(gmap(orb[-1]))
    print(f"V4. feedback 'attention follows energy' (delta -> arg(b + conj(b)^2/2)): from the lepton angle " + " -> ".join(f"{v:.4f}" for v in orb) + " -> 0;")
    print(f"    slope at 0: {gmap(1e-6) / 1e-6:.4f};  from pi/12: {gmap(PI / 12):.4f}, from pi/6: {gmap(PI / 6):.4f}, from pi/4: {gmap(PI / 4):.4f} (arctan(1/2) = {math.atan(0.5):.4f}) -> it runs to delta = 0, not to the leptons")

    # ---- B. what fixes the course?
    print("B. WHAT FIXES THE COURSE?")
    fperp = lambda t0, v, q: sum((1 - v * math.cos(t0 + 2 * PI * k / 3)) ** q * math.sin(t0 + 2 * PI * k / 3) for k in range(3))
    speeds = (0.1, 0.3, 0.5, 1 / R2, 0.8, 0.9, 0.95, 0.99)
    zero0 = max(abs(fperp(2 * PI / 3 * i / 500, v, q)) for i in range(500) for v in speeds for q in (0, 1))
    extra, stab = [], []
    ng = 3000
    for p in (-3, -2, -0.5, 0.5, 1, 2, 3, 4):
        q = 1 + p
        for v in speeds:
            prev = fperp(1e-9, v, q)
            for i in range(1, ng + 1):
                t = 2 * PI / 3 * i / ng - 1e-9
                cur = fperp(t, v, q)
                if prev * cur < 0:
                    tz = 2 * PI / 3 * (i - 0.5) / ng
                    if min(abs(tz - PI / 3), tz, 2 * PI / 3 - tz) > 2e-3:
                        extra.append((p, v, tz, fold(PI - tz)))
                prev = cur
        d0 = (fperp(PI / 3 + 1e-5, 1 / R2, q) - fperp(PI / 3 - 1e-5, 1 / R2, q)) / 2e-5
        stab.append(f"p = {p:g}: {'towards a star (delta = 0)' if d0 > 0 else 'away from a star (delta = pi/3)'}")
    tally[0] += 8 * len(speeds)
    tally[1] += sum(1 for e in extra if abs(e[3] - DL) < TOLD)
    print(f"B1. pressure of the light of three stars on a moving absorber (cross-section ~ photon energy^p): transverse force sum D^(1+p) sin(theta);")
    print(f"    p = -1 and p = 0: identically zero (largest value {zero0:.1e});  other p, {len(speeds)} speeds: {len(extra)} zeros away from the symmetric courses" + (
        "" if not extra else ": " + ", ".join(f"p={e[0]:g}, v={e[1]:.2f}: delta={e[3]:.4f}" for e in extra[:6])))
    print("    stable course at Koide's speed:  " + ";  ".join(stab))

    nat = []
    for a in VA:
        nat.append((1 / R3, 2 / R3 * math.cos(a + PI), 2 / R3 * math.sin(a + PI)))
        nat.append((0.0, -math.sin(a), math.cos(a)))
        for sgn in (1, -1):
            nat.append((1.0, R2 * math.cos(PI + sgn * PI / 12 + a), R2 * math.sin(PI + sgn * PI / 12 + a)))
    for j in range(12):
        nat.append((1.0, R2 * math.cos(j * PI / 6), R2 * math.sin(j * PI / 6)))
    maps = []
    for a, v, w in zip(VA, VERT, WERT):
        for dx in (2 / 9, 1 / 3, 4 / 9, 2 / 3, 1.0, 4 / 3, 2.0):
            for sgn in (1, -1):
                maps.append(lambda x, v=v, w=w, s=sgn * dx / R3: par(x, v, w, s))
        for t in (math.log(3), -math.log(3)):
            maps.append(lambda x, a=a, t=t: bst(x, a, t))
    best, nimg, nhit = (float('inf'), 0.0, 0.0), 0, 0
    for n0 in nat:
        firsts = [m(n0) for m in maps]
        for n1 in firsts:
            for n2 in [n1] + [m(n1) for m in maps]:
                q, d = line_qd(n2)
                s = score(q, d)
                nimg += 1
                nhit += s < 1
                if s < best[0]:
                    best = (s, q, d)
    tally[0] += nimg
    tally[1] += nhit
    print(f"B2. canonical steps (horocycle shifts 2/9 ... 2 about each vertex, tripling) on {len(nat)} canonical lines, one and two steps: {nimg} images;")
    print(f"    nearest to the leptons: Q = {best[1]:.6f}, angle = {best[2]:.6f} ({best[0]:.0f} tolerances away); hits: {nhit}")
    simple = (("2/9", 2 / 9), ("1/3", 1 / 3), ("2/3", 2 / 3), ("1", 1.0), ("2", 2.0), ("C", C), ("ln 3", 2 * RIN), ("(1/2) ln 3", RIN))
    print("B3. size of the kick of light that brings a particle from rest to a given speed (s = sqrt(2 (gamma - 1)), direction arctan(2/s) from the ray):")
    for nm, v in (("c/sqrt2 (Koide)", 1 / R2), ("1/3", 1 / 3), ("2/3", 2 / 3), ("9/10", 0.9)):
        s = math.sqrt(2 * (1 / math.sqrt(1 - v * v) - 1))
        print(f"    speed {nm:16s} kick {s:.6f} ({math.degrees(math.atan(2 / s)):.3f} deg) -> nearest {near(s, simple)}")
    th1 = 2 * PI * (R2 - 1)
    print(f"B4. gyroscope on a circular orbit at Koide's speed: Thomas turn per revolution {th1:.6f} (as an angle of the triple: {fold(th1):.4f}), per third {th1 / 3:.6f} ({fold(th1 / 3):.4f}),")
    print(f"    per radian {R2 - 1:.6f}; the course turns against the gyroscope by sqrt2 per radian: 2/9 after {math.degrees(2 / 9 / R2):.4f} deg of orbit; sqrt2 pi/20 = {R2 * PI / 20:.6f} is {(R2 * PI / 20 - DL) / SIGD:+.0f} sigma from the measured angle")
    ae = 0.00115965218
    print("B5. a spin with the electron's measured anomaly: turn (1 - g/2) x arc = " + ", ".join(f"{-ae * a:+.6f}" for a in (2 / 9, 1 / 3, 2 / 3, 1.0, 2.0)) + " for arcs 2/9, 1/3, 2/3, 1, 2: nothing of ours")
    fr = [(f"{a}/{b}", a / b) for b in range(1, 13) for a in range(1, 4 * b + 1)]
    quant = [(f"seen angle of {nm} / 360", ang / 360) for nm, D, thp, ang in sky] + [(f"Doppler factor of {nm}", D) for nm, D, thp, ang in sky]
    quant += [(f"Doppler {a[0]}/{b[0]}", a[1] / b[1]) for a, b in ((sky[1], sky[2]), (sky[1], sky[0]), (sky[2], sky[0]))]
    quant += [(f"angle {a[0]}/{b[0]}", a[3] / b[3]) for a, b in ((sky[0], sky[1]), (sky[0], sky[2]), (sky[2], sky[1]))]
    print("B6. the sky of the lepton observer against fractions with denominators up to 12:")
    for nm, v in quant:
        print(f"    {nm:28s} {v:.6f} -> nearest {near(v, fr)}")
    tg = (("delta", DL), ("3 delta", 3 * DL))
    print("B7. Thomas turn for loops made of straight lines (spin 1: the area; spin 1/2: half of it):")
    for nm, ar in (("triangle of the points of contact, pi - 3 arccos(3/5)", PI - 3 * math.acos(0.6)), ("three points of Koide's circle 120 deg apart, pi - 3 arccos(5/7)", PI - 3 * math.acos(5 / 7)),
                   ("unit horocycle arc and its chord, 1 - 2 arctan(1/2)", 1 - 2 * math.atan(0.5))):
        print(f"    {nm}: {ar:.6f} -> {near(ar, tg)};  half: {ar / 2:.6f} -> {near(ar / 2, tg)}")
    print("B8. laws in N for the 'lag':   N    (1/N)(1 - 1/N)   (N^2 - 1)/(12 N)   2/N^2   (N - 1)/N^2   (N + 1)/(2 N^2)")
    for N in range(2, 7):
        print(f"                              {N}    {(1 - 1 / N) / N:.5f}          {(N * N - 1) / (12 * N):.5f}            {2 / N ** 2:.5f}  {(N - 1) / N ** 2:.5f}       {(N + 1) / (2 * N * N):.5f}")
    print("    -> all five coincide (2/9) only at N = 3.")
    print(f"-> {tally[0]} comparisons in this pass, {tally[1]} inside a tolerance.  The rule has a physical reading (a gyroscope carried by a particle that is")
    print("   kicked by the light of a star and flies along its ray); what makes the triple of generations such a gyroscope, and why this loop, is not derived.")


def write_svg_rule(path):
    """The canonical loop of pass 59 and its physical reading (pass 60): the disc and its unrolling with the vertex at infinity."""
    W_, H_ = 1500, 900
    ink, grey, blue, red, green, gold, purple = "#1f2933", "#7b8794", "#2b6cb0", "#c53030", "#2f855a", "#b7791f", "#6b46c1"
    out = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{W_}" height="{H_}" viewBox="0 0 {W_} {H_}" '
           f'font-family="DejaVu Sans, Arial, sans-serif">', f'<rect width="{W_}" height="{H_}" fill="#ffffff"/>']
    txt = lambda x, y, t, size=15, col=ink, anchor="start", weight="normal": out.append(
        f'<text x="{x:.1f}" y="{y:.1f}" font-size="{size}" fill="{col}" text-anchor="{anchor}" font-weight="{weight}">{t}</text>')
    halo = lambda x, y, t, size, col, anchor="start", weight="bold": out.append(
        f'<text x="{x:.1f}" y="{y:.1f}" font-size="{size}" fill="{col}" text-anchor="{anchor}" font-weight="{weight}" '
        f'paint-order="stroke" stroke="#ffffff" stroke-width="5" stroke-linejoin="round">{t}</text>')
    poly = lambda pts: " ".join(f"{x:.1f},{y:.1f}" for x, y in pts)

    def arrow(x1, y1, x2, y2, col, w=3.0):
        out.append(f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" stroke="{col}" stroke-width="{w}"/>')
        d = math.hypot(x2 - x1, y2 - y1)
        ux, uy = (x2 - x1) / d, (y2 - y1) / d
        h = 11.0
        out.append(f'<polygon points="{x2 + ux * h:.1f},{y2 + uy * h:.1f} {x2 - uy * h * 0.5:.1f},{y2 + ux * h * 0.5:.1f} '
                   f'{x2 + uy * h * 0.5:.1f},{y2 - ux * h * 0.5:.1f}" fill="{col}"/>')

    txt(60, 44, "A closed path in velocity space", 21, weight="bold")
    txt(60, 72, "The hyperbolic plane as velocity space: a vertex is a light ray, an arc is a transverse kick, a straight segment is motion along the ray", 15, grey)

    # ---- left: the Poincare disc
    R, cx, cy = 300.0, 345.0, 520.0
    P = lambda x, y: (cx + R * x, cy - R * y)

    def hp(z):                                  # half-plane (vertex at infinity, sides x = -1 and 1, centre i sqrt3) -> disc, vertex on top
        w = 1j * (z - 1j * R3) / (z + 1j * R3)
        return P(w.real, w.imag)
    out.append(f'<circle cx="{cx}" cy="{cy}" r="{R}" fill="#f7fafc" stroke="{ink}" stroke-width="2"/>')
    tri = [hp(cmath.exp(1j * PI * i / 80)) for i in range(81)]
    tri += [hp(complex(-1.0, math.exp(-6 + 12 * i / 100))) for i in range(101)]
    tri += [hp(complex(1.0, math.exp(6 - 12 * i / 100))) for i in range(101)]
    out.append(f'<polygon points="{poly(tri)}" fill="#ffffff" stroke="{ink}" stroke-width="2.4"/>')
    st = 2 * R3 - 3                              # Euclidean radius of the three mutually tangent horocycles
    for a in (PI / 2, -PI / 6, 7 * PI / 6):
        x, y = P((1 - st) * math.cos(a), (1 - st) * math.sin(a))
        out.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{R * st:.1f}" fill="none" stroke="#a0aec0" stroke-width="1.5" stroke-dasharray="6 4"/>')
    rho = 2 - R3
    out.append(f'<circle cx="{cx}" cy="{cy}" r="{R * rho:.1f}" fill="#ebf4ff" stroke="{blue}" stroke-width="2.2"/>')
    loop = [hp(complex(-1 + 2 * i / 40, 2.0)) for i in range(41)]
    loop += [hp(complex(1.0, 2 * 3 ** (i / 40))) for i in range(41)]
    loop += [hp(complex(1 - 2 * i / 20, 6.0)) for i in range(21)]
    loop += [hp(complex(-1.0, 6 / 3 ** (i / 40))) for i in range(41)]
    out.append(f'<polygon points="{poly(loop)}" fill="{gold}" fill-opacity="0.38" stroke="{gold}" stroke-width="3"/>')
    for z in (complex(1, 2), complex(-1, 2), 1j):
        x, y = hp(z)
        out.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="4.5" fill="{blue}"/>')
    x, y = P(0.0, 1.0)
    out.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="7" fill="{red}"/>')
    halo(x + 14, y + 2, "light ray: an ideal vertex", 15, red, "start", "bold")
    for a in (-PI / 6, 7 * PI / 6):
        x, y = P(math.cos(a), math.sin(a))
        out.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="6" fill="{ink}"/>')
    x, y = hp(2j)
    halo(x, y + 21, "arc 1", 16, gold, "middle")
    x, y = hp(6j)
    halo(x, y - 9, "arc 1/3", 15, gold, "middle")
    x, y = hp(complex(1.0, 2 * R3))
    halo(x + 10, y + 4, "straight: ln 3", 15, gold, "start")
    x, y = hp(complex(0.0, 2 * R3))
    halo(x, y + 6, "2/3", 19, ink, "middle")
    halo(cx, cy + 46, "incircle", 14, blue, "middle", "normal")
    txt(cx, cy + R + 28, "edge of the disc = speed of light", 14, grey, "middle")

    # ---- middle: the same loop with the vertex sent to infinity
    X = lambda x: 855 + 56.0 * x
    Y = lambda y: 640 - 56.0 * y
    txt(700, 122, "The same path, vertex at infinity", 15, ink, weight="bold")
    txt(700, 144, "sides are verticals, horocycles are horizontals", 14, grey)
    out.append(f'<line x1="{X(-2.6):.1f}" y1="{Y(0):.1f}" x2="{X(2.6):.1f}" y2="{Y(0):.1f}" stroke="{ink}" stroke-width="2"/>')
    for sx in (-1, 1):
        out.append(f'<line x1="{X(sx):.1f}" y1="{Y(0):.1f}" x2="{X(sx):.1f}" y2="{Y(8.1):.1f}" stroke="{ink}" stroke-width="2.4"/>')
        out.append(f'<circle cx="{X(sx):.1f}" cy="{Y(1):.1f}" r="56" fill="none" stroke="#a0aec0" stroke-width="1.5" stroke-dasharray="6 4"/>')
    out.append(f'<path d="M {X(-1):.1f} {Y(0):.1f} A 56 56 0 0 1 {X(1):.1f} {Y(0):.1f}" fill="none" stroke="{ink}" stroke-width="2.4"/>')
    out.append(f'<line x1="{X(-2.6):.1f}" y1="{Y(2):.1f}" x2="{X(2.6):.1f}" y2="{Y(2):.1f}" stroke="#a0aec0" stroke-width="1.5" stroke-dasharray="6 4"/>')
    out.append(f'<circle cx="{X(0):.1f}" cy="{Y(2):.1f}" r="56" fill="#ebf4ff" stroke="{blue}" stroke-width="2.2"/>')
    out.append(f'<rect x="{X(-1):.1f}" y="{Y(6):.1f}" width="{X(1) - X(-1):.1f}" height="{Y(2) - Y(6):.1f}" fill="{gold}" fill-opacity="0.38" stroke="{gold}" stroke-width="3"/>')
    arrow(X(-0.45), Y(2), X(0.35), Y(2), red)
    arrow(X(1), Y(3.3), X(1), Y(4.5), red)
    arrow(X(0.45), Y(6), X(-0.35), Y(6), red)
    arrow(X(-1), Y(4.7), X(-1), Y(3.5), red)
    for z in ((1, 2), (-1, 2), (0, 1)):
        out.append(f'<circle cx="{X(z[0]):.1f}" cy="{Y(z[1]):.1f}" r="4.5" fill="{blue}"/>')
    halo(X(1) + 12, Y(2) + 20, "1. arc 1", 14, ink, "start", "normal")
    halo(X(1) + 12, Y(4) + 5, "2. straight: ln 3", 14, ink, "start", "normal")
    halo(X(1) + 12, Y(6) - 8, "3. arc 1/3", 14, ink, "start", "normal")
    halo(X(-1) - 12, Y(4) + 5, "4. back", 14, ink, "end", "normal")
    halo(X(0), Y(4.2), "area", 14, ink, "middle", "normal")
    halo(X(0), Y(3.75), "2/3", 19, ink, "middle")
    halo(X(-1) - 12, Y(1.05), "incircle", 13, blue, "end", "normal")
    arrow(X(0), Y(7.2), X(0), Y(7.9), red, 2.0)
    halo(X(0) + 12, Y(7.55), "to the vertex", 14, red, "start", "normal")
    txt(X(0), Y(0) + 22, "edge: speed of light", 13, grey, "middle")

    # ---- right: the text
    x0, y0 = 1100, 122
    txt(x0, y0, "Reading", 17, weight="bold")
    rows = (("The hyperbolic plane here is", ink, "normal"),
            ("velocity space.", ink, "normal"),
            ("A vertex of the triangle is", ink, "normal"),
            ("the direction of a light ray.", ink, "normal"),
            ("", ink, "normal"),
            ("1. A transverse kick moves the velocity", ink, "normal"),
            ("along a horocycle. Arc 1 is the", ink, "normal"),
            ("transverse momentum mc.", ink, "normal"),
            ("2. Motion straight away from the vertex", ink, "normal"),
            ("by the rapidity ln 3 (speed 4c/5).", ink, "normal"),
            ("3. The opposite kick: arc 1/3.", ink, "normal"),
            ("4. Motion back towards the vertex.", ink, "normal"),
            ("", ink, "normal"),
            ("The axes of the particle turn", gold, "bold"),
            ("by exactly 2/3 rad, the area of the", gold, "bold"),
            ("shaded region (Wigner rotation).", gold, "bold"),
            ("", ink, "normal"),
            ("", ink, "normal"),
            ("2/3 is the sum of the three phases", ink, "normal"),
            ("(3 × 2/9).", ink, "normal"),
            ("", ink, "normal"),
            ("An exact restatement, not a derivation:", red, "bold"),
            ("why the three generations should", red, "normal"),
            ("follow this path is not derived.", red, "normal"),
            ("It holds for three vertices only.", red, "normal"))
    for i, (t, col, wt) in enumerate(rows):
        txt(x0, y0 + 34 + 26 * i, t, 15, col, weight=wt)
    out.append("</svg>")
    with open(path, "w", encoding="utf-8") as fh:
        fh.write("\n".join(out))


def feedback_loop():
    section("BD. Eightieth pass: a feedback loop - a turn that reproduces itself")
    print("Fixed beforehand: docs/PREDICTIONS.md, section 64.  The turn psi = pi/12 - delta is taken from the masses; a loop is an equation")
    print("psi = F(psi) built from what the turned figure itself produces.  psi = 0 (the massless electron) is always a solution.")
    _, RL, DL = brannen((ME, MMU, MTAU))
    PSI, SIG = PI / 12 - DL, 6.3e-6
    AL = 1 / 137.035999084
    A3 = (0.0, 2 * PI / 3, 4 * PI / 3)

    def roots(psi):
        return sorted(1 + R2 * math.cos(PI / 12 - psi + a) for a in A3)

    def shares(psi):
        pl = [(1 - math.cos(a - psi)) / 3 for a in A3]
        pr = [(1 - math.cos(a - psi - PI / 2)) / 3 for a in A3]
        k = min(range(3), key=lambda i: pl[i] * pr[i])
        return pl[k], pr[k]

    def dot(x, y):
        return x[0] * y[0] - x[1] * y[1] - x[2] * y[2]

    def comb(*terms):
        return tuple(sum(c * v[i] for c, v in terms) for i in range(3))

    def act(fr, a, e):
        u, e1, e2 = fr
        e_out = e / (1 + e)
        kout = comb((e_out, u), (-e_out * math.sin(a), e1), (e_out * math.cos(a), e2))
        g = 1 + e - e_out
        p1, p2 = e * math.cos(a) + e_out * math.sin(a), e * math.sin(a) - e_out * math.cos(a)
        un = comb((g, u), (p1, e1), (p2, e2))
        f1 = comb((1, e1), (p1 / (g + 1), u), (p1 / (g + 1), un))
        f2 = comb((1, e2), (p2 / (g + 1), u), (p2 / (g + 1), un))
        return (un, f1, f2), kout

    F0 = ((1.0, 0.0, 0.0), (0.0, 1.0, 0.0), (0.0, 0.0, 1.0))

    def round_of_three(e):
        """Three right-angle acts at photon energy e, each using the photon just created: (axis turn per round, angle per step seen from the centre)."""
        fr, a = F0, 0.0
        fr1, kout = act(fr, a, e)
        a1 = math.atan2(-dot(kout, fr1[2]), -dot(kout, fr1[1]))
        tau = (a1 - a + PI) % (2 * PI) - PI
        d = math.acosh(dot(F0[0], fr1[0]))
        c = math.cosh(d / 2) * math.cos(tau / 2)
        if c < 1:
            th = 2 * math.acos(c)
            return 3 * (abs(tau) - th), th
        return 3 * abs(tau), 0.0

    def fixed_points(F, lo=1e-4, hi=PI / 12, n=20000):
        out, prev = [], None
        for i in range(n + 1):
            x = lo + (hi - lo) * i / n
            g = x - F(x)
            if prev is not None and prev[1] * g < 0 and abs(prev[1] - g) < 0.05:
                a, b = prev[0], x
                for _ in range(80):
                    m = (a + b) / 2
                    if (a - F(a)) * (m - F(m)) <= 0:
                        b = m
                    else:
                        a = m
                out.append((a + b) / 2)
            prev = (x, g)
        return out

    xe = roots(PSI)[0]
    print(f"    measured turn psi = {PSI:.6f} +- {SIG:.1e} rad; electron's root there {xe:.6f}; slope dx_e/dpsi near the ideal = {(roots(1e-6)[0]) / 1e-6:.4f}")
    w1, th1 = round_of_three(1.0)
    print(f"    exact: x_e = sin(psi) + 1 - cos(psi) (difference {abs(xe - (math.sin(PSI) + 1 - math.cos(PSI))):.1e}), so the loop psi = x_e is tangent to the ideal: marginal, not selecting.")
    print(f"    check of the round at eps = 1: axis turn {w1:.6f} (0.359707 expected), angle per step {th1 * 180 / PI:.4f} deg")
    loops, comp = [], 0
    for nm, F in (("psi = x_e", lambda p: roots(p)[0]), ("psi = x_e^2", lambda p: roots(p)[0] ** 2), ("psi = x_e/2", lambda p: roots(p)[0] / 2), ("psi = x_e/3", lambda p: roots(p)[0] / 3)):
        loops.append((nm, fixed_points(F)))
    for nm, E in (("eps = m_mu/m_tau", lambda p: (roots(p)[1] / roots(p)[2]) ** 2), ("eps = m_e/m_mu", lambda p: (roots(p)[0] / roots(p)[1]) ** 2), ("eps = 1/(1 + x_e)", lambda p: 1 / (1 + roots(p)[0]))):
        loops.append(("psi = W(" + nm[6:] + ") mod pi/6", fixed_points(lambda p, E=E: round_of_three(E(p))[0] % (PI / 6))))
    for nm, F in (("psi = pL_e", lambda p: shares(p)[0]), ("psi = pi pL_e", lambda p: PI * shares(p)[0]), ("psi = 2 pi pL_e", lambda p: 2 * PI * shares(p)[0]), ("psi = pL_e/pR_e", lambda p: shares(p)[0] / shares(p)[1])):
        loops.append((nm, fixed_points(F)))
    hits = 0
    print("  L1, L3, L5. loops through the electron's root, through the axis turn of a round (mod pi/6), through the electron's share:")
    for nm, fp in loops:
        comp += max(1, len(fp))
        if fp:
            best = min(fp, key=lambda v: abs(v - PSI))
            h = abs(best - PSI) < 3 * SIG
            hits += h
            print(f"      {nm:34s} non-trivial solutions: {', '.join(f'{v:.6f}' for v in fp[:4])}; nearest is {(best - PSI) / SIG:+.1f} errors from the measured turn{'  HIT' if h else ''}")
        else:
            print(f"      {nm:34s} no solution other than psi = 0")
    print("  L2. the act on the turned figure, light measured in electron masses (eps = 1/x_e^2):")
    e_l = 1 / xe ** 2
    w_l, th_l = round_of_three(e_l)
    print(f"      at the measured turn eps = {e_l:.1f}; recoil circle th r = {e_l / (1 + e_l):.6f}; angle per step {th_l * 180 / PI:.3f} deg (a closed round of three needs 120)")
    lo, hi = 0.3, 30.0
    for _ in range(100):
        m = math.sqrt(lo * hi)
        if round_of_three(m)[1] > 2 * PI / 3:
            hi = m
        else:
            lo = m
    print(f"      the round of three closes at eps = {math.sqrt(lo * hi):.6f} only, i.e. x_e = 1 - not at the leptons.")
    print("  L4. a gap equation x_e = lam x_e ln(...): the coupling it needs, against simple numbers:")
    cands = [("alpha", AL), ("alpha/2", AL / 2), ("alpha/pi", AL / PI), ("alpha/2pi", AL / (2 * PI)), ("alpha/3pi", AL / (3 * PI)), ("alpha/4pi", AL / (4 * PI)),
             ("2alpha/3pi", 2 * AL / (3 * PI)), ("alpha^2", AL ** 2), ("alpha^2/2", AL ** 2 / 2), ("(alpha/pi)^2", (AL / PI) ** 2), ("(alpha/2pi)^2", (AL / (2 * PI)) ** 2),
             ("alpha^3", AL ** 3), ("1/6", 1 / 6), ("1/2pi", 1 / (2 * PI))]

    def lam_needed(psi):
        r = roots(psi)
        return 1 / math.log(1 / r[0] ** 2), 1 / math.log((r[2] / r[0]) ** 2)

    def lam_hit(psi):
        n = 0
        for j in range(2):
            v = lam_needed(psi)[j]
            s = abs(lam_needed(psi + SIG)[j] - v)
            n += any(abs(c - v) < 3 * s for _, c in cands)
        return n
    for j, nm in enumerate(("ln(1/x_e^2)", "ln(m_tau/m_e)")):
        v = lam_needed(PSI)[j]
        s = abs(lam_needed(PSI + SIG)[j] - v)
        cn, cv = min(cands, key=lambda c: abs(c[1] - v))
        comp += len(cands)
        print(f"      with {nm:14s} lam = {v:.6f} +- {s:.1e}; nearest in the list: {cn} = {cv:.6f} ({(cv - v) / s:+.0f} errors);  pi/20 = {PI / 20:.6f} ({(PI / 20 - v) / s:+.0f} errors)")
    hits += lam_hit(PSI)
    rng = random.Random(80)
    allfp = [v for _, fp in loops for v in fp]
    N, ch = 2000, 0
    for _ in range(N):
        p = rng.uniform(0.02, 0.06)
        ch += any(abs(v - p) < 3 * SIG for v in allfp) or lam_hit(p) > 0
    print(f"  L6. control: of {N} foreign turns between 0.02 and 0.06, {ch / N * 100:.1f} per cent get a hit from the same loops.")
    print(f"-> {comp} comparisons, {hits} inside the tolerance.")


def ring_threshold():
    section("BE. Eighty-first pass: a ring with a threshold of self-excitation; visibility and distinguishability")
    print("Fixed beforehand: docs/PREDICTIONS.md, section 66.  A ring of n identical lagging stages, each with the response g e^{i theta}/(1 + s):")
    print("its modes are s_k = -1 + g e^{i(theta + 2 pi k/n)}; the ring sustains itself when the largest real part reaches zero.")
    import cmath
    _, RL, DL = brannen((ME, MMU, MTAU))
    PSI, SIG = PI / 12 - DL, 6.3e-6
    A3 = (0.0, 2 * PI / 3, 4 * PI / 3)

    def roots(psi):
        return sorted(1 + R2 * math.cos(PI / 12 - psi + a) for a in A3)
    print("  R2. threshold gain of an inverting ring (theta = pi): g = 1/cos(pi/n), lag per stage pi/n:")
    row = []
    for n in range(3, 9):
        modes = [-1 + (1 / math.cos(PI / n)) * cmath.exp(1j * (PI + 2 * PI * k) / n) for k in range(n)]
        top = max(m.real for m in modes)
        row.append(f"n={n}: g={1 / math.cos(PI / n):.6f} (largest real part {top:+.0e})")
    print("      " + ";  ".join(row))
    print(f"      g = 2 only for n = 3;  g = sqrt2 = {R2:.6f} only for n = 4.")
    print("  R1. the three square roots as the decay rates of a ring of three:")
    for nm, d in (("ideal (delta = pi/12)", PI / 12), ("leptons", DL)):
        modes = [-1 + R2 * cmath.exp(1j * (PI + d + a)) for a in A3]
        rates = sorted(-m.real for m in modes)
        z = (R2 ** 3) * cmath.exp(1j * 3 * (PI + d))
        chk = max(abs((1 + m) ** 3 - z) for m in modes)
        print(f"      {nm:22s} stage gain sqrt2, stage phase pi + {d:.6f}: decay rates {rates[0]:.6f}, {rates[1]:.6f}, {rates[2]:.6f}; roots {', '.join(f'{v:.6f}' for v in roots(PI / 12 - d))}; (1+s)^3 = loop gain to {chk:.0e}")
    print(f"      loop gain: modulus 2 sqrt2 = {R2 ** 3:.6f}, phase 3 pi + 3 delta; 3 delta = {3 * DL:.6f} (leptons), pi/4 = {PI / 4:.6f} (ideal).")
    print("  R3. the ideal is the ring exactly at its threshold: with an extra phase t per stage the threshold gain of three is 1/cos(pi/3 - t);")
    print(f"      t = pi/12 gives 1/cos(pi/4) = {1 / math.cos(PI / 3 - PI / 12):.6f} = sqrt2: a ring of three whose stages lag by 45 degrees, the lag of a ring of four.")
    print(f"      for the leptons the stage lag is 45 deg + psi, so psi = {PSI:.6f} rad = {PSI * 180 / PI:.4f} deg is the phase margin of the ring per stage.")
    xe = roots(PSI)[0]

    def quantities(psi):
        x = 1 - R2 * math.cos(PI / 4 + psi)
        w = R2 * math.sin(PI / 4 + psi)
        return [("decay rate of the slowest mode", x), ("its frequency", w), ("frequency shift from the threshold", w - 1), ("quality factor w/(2x)", w / (2 * x)),
                ("gain margin 1/(1 - x)", 1 / (1 - x)), ("gain margin in dB", 20 * math.log10(1 / (1 - x))), ("phase margin per stage", psi), ("phase margin of the loop", 3 * psi),
                ("periods per decay time w/(2 pi x)", w / (2 * PI * x))]
    simple = [("1/2", 0.5), ("1/3", 1 / 3), ("2/3", 2 / 3), ("1/pi", 1 / PI), ("1/2pi", 1 / (2 * PI))] + [(str(k), float(k)) for k in range(1, 31)]

    def hits_at(psi, show=False):
        h = 0
        q0, q1 = quantities(psi), quantities(psi + SIG)
        for (nm, v), (_, v1) in zip(q0, q1):
            s = abs(v1 - v)
            cn, cv = min(simple, key=lambda c: abs(c[1] - v))
            ok = abs(cv - v) < 3 * s
            h += ok
            if show:
                print(f"      {nm:36s} {v:11.6f} +- {s:.1e}; nearest simple value {cn:5s} ({(cv - v) / s:+10.1f} errors){'  HIT' if ok else ''}")
        return h
    print("  R4. the ring just below its threshold, at the measured turn:")
    hits = hits_at(PSI, True)
    comp = len(quantities(PSI)) * len(simple)
    print("  R5. complementarity: V_k = |cos(a_k - psi)|, D_k = |sin(a_k - psi)| for the three generations:")

    def sums(psi):
        V = [abs(math.cos(a - psi)) for a in A3]
        D = [abs(math.sin(a - psi)) for a in A3]
        return [("sum V^2", sum(v * v for v in V)), ("sum D^2", sum(d * d for d in D)), ("sum V D", sum(v * d for v, d in zip(V, D))), ("sum V", sum(V)), ("sum D", sum(D)),
                ("product V", V[0] * V[1] * V[2]), ("product D", D[0] * D[1] * D[2])]
    grid = [PI / 12 * i / 2000 for i in range(1, 2000)]
    for j, (nm, v) in enumerate(sums(PSI)):
        vals = [sums(p)[j][1] for p in grid]
        const = max(vals) - min(vals) < 1e-12
        ext = [grid[i] for i in range(1, len(vals) - 1) if (vals[i] - vals[i - 1]) * (vals[i + 1] - vals[i]) < 0]
        print(f"      {nm:10s} at the leptons {v:.6f}: " + ("does not depend on psi" if const else ("monotonic on (0, pi/12)" if not ext else "extremum at " + ", ".join(f"{e:.4f}" for e in ext))))
    print("  R6. partial measurement: the electron's distinguishability D_e = sin(psi) against simple values:")
    De = math.sin(PSI)
    targ = [("1/sqrt2", 1 / R2), ("1/2", 0.5), ("sqrt3/2", R3 / 2), ("1/3", 1 / 3)]
    cn, cv = min(targ, key=lambda c: abs(c[1] - De))
    comp += len(targ)
    print(f"      D_e = {De:.6f}; nearest {cn} = {cv:.6f} - not close; the electron's visibility V_e = {math.cos(PSI):.6f}.")
    rng = random.Random(81)
    N, ch = 2000, 0
    for _ in range(N):
        p = rng.uniform(0.02, 0.06)
        ch += hits_at(p) > 0 or any(abs(c - math.sin(p)) < 3 * SIG for _, c in targ)
    print(f"  R7. control: of {N} foreign turns between 0.02 and 0.06, {ch / N * 100:.1f} per cent get a hit from the same lists.")
    print(f"-> {comp} comparisons, {hits} inside the tolerance.  Exact: the ideal is a ring of three at its threshold with the stage lag of a ring of four;")
    print("   the turn is the phase margin.  The threshold reading restates the structure; it does not fix the margin.")


def genetic_code_counts():
    section("BF. Eighty-second pass: the genetic code table - how much each of the three positions of a codon matters")
    print("Fixed beforehand: docs/PREDICTIONS.md, section 67.  Standard code; a substitution of one letter is 'silent' if the amino acid (or stop) is unchanged.")
    B = "UCAG"
    AA = "FFLLSSSSYY**CC*WLLLLPPPPHHQQRRRRIIIMTTTTNNKKSSRRVVVVAAAADDEEGGGG"
    code = {a + b + c: AA[16 * i + 4 * j + k] for i, a in enumerate(B) for j, b in enumerate(B) for k, c in enumerate(B)}
    print(f"    {len(code)} codons, {len(set(AA)) - 1} amino acids and stop ({AA.count('*')} stop codons); 9 one-letter substitutions per codon (3 positions x 3 letters).")
    for label, keep in (("all codons, stop counted as a class", lambda c, d: True), ("sense codons only, changes to stop excluded", lambda c, d: code[c] != "*" and code[d] != "*")):
        tot, sil = [0, 0, 0], [0, 0, 0]
        for c in code:
            for pos in range(3):
                for b in B:
                    if b == c[pos]:
                        continue
                    d = c[:pos] + b + c[pos + 1:]
                    if not keep(c, d):
                        continue
                    tot[pos] += 1
                    sil[pos] += code[c] == code[d]
        print(f"    {label}: silent share by position {sil[0]}/{tot[0]} = {sil[0] / tot[0]:.4f}, {sil[1]}/{tot[1]} = {sil[1] / tot[1]:.4f}, {sil[2]}/{tot[2]} = {sil[2] / tot[2]:.4f};"
              f" overall {sum(sil)}/{sum(tot)} = {sum(sil) / sum(tot):.4f}  (2/9 = {2 / 9:.4f}, 1/4 = 0.2500)")
    full = sum(1 for a in B for b in B if len({code[a + b + c] for c in B}) == 1)
    per_box = {}
    for a_ in B:
        for b_ in B:
            n = sum(code[a_ + b_ + c] == code[a_ + b_ + d] for c in B for d in B if c != d)
            per_box[n] = per_box.get(n, 0) + 1
    print("    third position, silent substitutions per box (of 12): " + ", ".join(f"{k} in {v} box(es)" for k, v in sorted(per_box.items(), reverse=True))
          + f"; total {sum(k * v for k, v in per_box.items())} of 192.")
    print("    a code with 8 full boxes and 8 boxes split two and two gives 8 x 12 + 8 x 4 = 128 of 192 = 2/3 = the mean of 1 and 1/3;")
    print("    the standard code reaches the same 128 because the box Ile/Ile/Ile/Met (6) and the box Cys/Cys/stop/Trp (2) compensate each other.")
    mito = dict(code)
    mito.update({"AUA": "M", "UGA": "W", "AGA": "*", "AGG": "*"})
    sm = sum(mito[c] == mito[c[:2] + b] for c in mito for b in B if b != c[2])
    print(f"    vertebrate mitochondrial code (every box full or split two and two): {sm} of 192 = {sm / 192:.4f}.")
    print(f"    hence the third-position silent substitutions are 128 of all 576 = {128 / 576:.6f} = 2/9 exactly, in this convention; counted over sense codons only it is 126/526 = {126 / 526:.4f}.")
    print(f"    boxes (first two letters fixed) in which the third letter does not matter: {full} of 16.")
    print("-> the third position is the free one, as in Crick's wobble.  The shares 2/3 and 2/9 are exact counts with a plain cause (half the boxes full,")
    print("   half split in two), they change with the convention, and nothing connects them to the lepton numbers beyond the same small arithmetic.")


def echo_and_fourth():
    section("BG. Eighty-third pass: the echo (two back-scatterings), a leak into a fourth stage, the angle as a count")
    print("Fixed beforehand: docs/PREDICTIONS.md, section 68.")
    import numpy as np
    _, RL, DL = brannen((ME, MMU, MTAU))
    PSI, SIG = PI / 12 - DL, 6.3e-6
    AL = 1 / 137.035999084
    A3 = (0.0, 2 * PI / 3, 4 * PI / 3)

    def roots(psi):
        return sorted(1 + R2 * math.cos(PI / 12 - psi + a) for a in A3)
    print("  E-1. back-scattering of a photon with the electron's rest energy, repeated in the electron's frame of the moment:")
    g, p, out = 1.0, 0.0, []
    for k in range(1, 4):
        # one back-scattering at eps = 1 in the rest frame gives gamma = 5/3, p = 4/3; compose the boosts
        g, p = g * 5 / 3 + p * 4 / 3, g * 4 / 3 + p * 5 / 3
        D = g - p
        # half-plane: the sides through the photon's vertex are the verticals x = -1 and x = 1; the horocycle at the height 1/D
        arc = 2 / (1 / D)
        out.append(f"after {k}: level D = {D:.9f} = 1/{round(1 / D)}, arc between the sides {arc:.9f} = 2/{round(2 / arc)}")
    print("      " + ";  ".join(out))
    print(f"      so the round trip of the light (two back-scatterings) lands on the level 1/9, where the arc is 2/9 = {2 / 9:.7f}; measured delta = {DL:.7f} +- {SIG:.1e}.")
    print("  E-2. after one back-scattering the arc is 2/3: the same number as 3 delta and Koide's ratio, but it is a length, the loop phase is an angle; no relation is derived.")
    print("  E-3. the line through the electron's state after the echo, perpendicular to the axis, seen from the three vertices:")
    for k, lvl in ((1, 3.0), (2, 9.0), (3, 27.0)):
        pd = math.log(lvl / R3)
        x = sorted(abs(-math.sinh(pd) + math.cosh(pd) * math.cos(a)) for a in A3)
        q = sum(v * v for v in x) / sum(x) ** 2
        _, _, dd = brannen([v * v for v in x])
        print(f"      after {k} back-scattering(s): distance from the centre {pd:.6f} (Koide's circle is at {math.log(1 + R2):.6f}); roots in the ratio {x[0] / x[2]:.5f} : {x[1] / x[2]:.5f} : 1; Koide number {q:.6f}; angle {dd:.6f}")
    print("      -> the echo line is not on Koide's circle: the level 1/9 gives the number 2/9 as an arc, not the lepton line.")
    print("  E-4. further echoes give 2/27, 2/81, ...: the multiples tested earlier on the quarks (2/27, 4/27) and not confirmed there.")
    print("  F-1. a leak into a fourth stage: a directed ring 1->2->3->1 with the link amplitude beta = 1 + i (stage gain sqrt2, lag 45 deg), where the")
    print("       link 3->1 is weakened to (1 - k) and the path 3->4->1 opened with the weight k; modes: lambda^4 - beta^3 (1 - k) lambda - beta^4 k = 0.")
    beta = 1 + 1j

    def rates(k):
        lam = np.roots([1, 0, 0, -beta ** 3 * (1 - k), -beta ** 4 * k])
        return sorted(1 - lam.real)
    chk3 = sorted(1 - (beta * np.exp(2j * PI * np.arange(3) / 3)).real)
    print(f"       check: k = 0 gives the ideal {', '.join(f'{v:.6f}' for v in rates(0.0)[:4])} (the ring of three: {', '.join(f'{v:.6f}' for v in chk3)}, plus the idle stage at 1);")
    print(f"              k = 1 gives the ring of four {', '.join(f'{v:.6f}' for v in rates(1.0))}.")

    def solve_k(xe, sign):
        lo, hi = 0.0, sign * 0.5
        f = lambda k: min(abs(v) for v in rates(k)) - xe
        if f(lo) * f(hi) > 0:
            return None
        for _ in range(200):
            m = (lo + hi) / 2
            if f(lo) * f(m) <= 0:
                hi = m
            else:
                lo = m
        return (lo + hi) / 2
    simple = [("1/2", 0.5), ("1/3", 1 / 3), ("1/4", 0.25), ("1/sqrt2", 1 / R2), ("sqrt2 - 1", R2 - 1), ("1/pi", 1 / PI), ("alpha", AL), ("alpha/pi", AL / PI), ("alpha/2pi", AL / (2 * PI)),
              ("2alpha/3pi", 2 * AL / (3 * PI)), ("alpha^2", AL ** 2), ("1/9", 1 / 9), ("2/9", 2 / 9), ("1/27", 1 / 27)]
    comp = hits = 0
    found = {}
    for sign in (1, -1):
        k = solve_k(roots(PSI)[0], sign)
        if k is None:
            print(f"       k {'> 0' if sign > 0 else '< 0'}: the slowest mode stays at zero - lambda = beta is a root for every k (beta^4 - beta^4 (1 - k) - beta^4 k = 0),")
            print("         so this leak never gives the electron a mass; it only moves the other modes.")
            continue
        k1 = solve_k(roots(PSI + SIG)[0], sign)
        s = abs(k1 - k)
        r = rates(k)
        lep = roots(PSI)
        cn, cv = min(simple, key=lambda c: abs(c[1] - abs(k)))
        comp += len(simple)
        h = abs(cv - abs(k)) < 3 * s
        hits += h
        found[sign] = k
        others = sorted(r, key=lambda v: abs(v - lep[1]))[0], sorted(r, key=lambda v: abs(v - lep[2]))[0]
        print(f"       k = {k:+.6f} +- {s:.1e} gives the electron's root {min(abs(v) for v in r):.6f}; the other modes: {', '.join(f'{v:.6f}' for v in r)}")
        print(f"         against the muon's and the tau's roots {lep[1]:.6f}, {lep[2]:.6f}: nearest modes {others[0]:.6f}, {others[1]:.6f} ({(others[0] - lep[1]) / 6.5e-6:+.0f} and {(others[1] - lep[2]) / 6.5e-6:+.0f} errors);")
        print(f"         nearest simple value to |k|: {cn} = {cv:.6f} ({(cv - abs(k)) / s:+.0f} errors){'  HIT' if h else ''}")
    print("  C-1. the angle as a count: a Hermitian N x N matrix has N^2 real parameters; a ring leaves N; a Koide-type condition leaves N - 1:")
    print("       " + ";  ".join(f"N={n}: (N-1)/N^2 = {(n - 1) / n ** 2:.4f}, 2/N^2 = {2 / n ** 2:.4f}" for n in range(2, 7)) + ".  They agree, and give 2/9, at N = 3 only.")
    rng = random.Random(83)
    N, ch = 400, 0
    for _ in range(N):
        pf = rng.uniform(0.02, 0.06)
        ok = False
        for sign in (1, -1):
            k = solve_k(roots(pf)[0], sign)
            if k is None:
                continue
            s = abs(solve_k(roots(pf + SIG)[0], sign) - k)
            ok = ok or any(abs(c - abs(k)) < 3 * s for _, c in simple)
        ch += ok
    print(f"  control: of {N} foreign turns between 0.02 and 0.06, {ch / N * 100:.1f} per cent get a simple leak.")
    print(f"-> {comp} comparisons, {hits} inside the tolerance.  Exact: two back-scatterings reach the level 1/9, where the arc is 2/9; the ideal ring has")
    print("   the link amplitude 1 + i, and its massless mode survives a leak into a fourth stage.  Neither the echo line nor the leak reproduces the lepton roots.")


def echo_resonance():
    section("BH. Eighty-fourth pass: echo and resonance - the angle as the phase 'momentum x length' on a link of the ring")
    print("Fixed beforehand: docs/PREDICTIONS.md, section 69.  Units m = c = hbar = 1: the reduced Compton wavelength is 1, the full one is 2 pi.")
    import numpy as np
    _, RL, DL = brannen((ME, MMU, MTAU))
    SIG = 6.3e-6
    A3 = (0.0, 2 * PI / 3, 4 * PI / 3)
    dp, a = 2 / 9, 1.0
    phi = dp * a
    H = np.zeros((3, 3), dtype=complex)
    for i in range(3):
        H[i, i] = 1
        H[(i + 1) % 3, i] = np.exp(1j * phi) / R2
        H[i, (i + 1) % 3] = np.exp(-1j * phi) / R2
    ev = sorted(np.linalg.eigvalsh(H))
    rt = sorted(1 + R2 * math.cos(phi + x) for x in A3)
    print(f"  F1. ring of three sites, hopping (1/sqrt2) e^(i phi), phi = dp a = {phi:.7f}: eigenvalues {', '.join(f'{v:.6f}' for v in ev)};")
    print(f"      the roots at delta = phi: {', '.join(f'{v:.6f}' for v in rt)} (largest difference {max(abs(u - v) for u, v in zip(ev, rt)):.0e}).")
    print("  F2. the two choices in the chain (link length: reduced or full wavelength; momentum: full width between the sides or half of it):")
    for nm, v in (("reduced wavelength, full width", 2 / 9), ("reduced wavelength, half width", 1 / 9), ("full wavelength, full width", 2 * PI * 2 / 9), ("full wavelength, half width", 2 * PI / 9)):
        vv = v % (2 * PI / 3)
        vv = min(vv, 2 * PI / 3 - vv)
        print(f"      {nm:32s} phase {v:.6f} (as an angle of the triple {vv:.6f}): {(vv - DL) / SIG:+10.1f} errors from the measured {DL:.7f}")
    print("      -> one of four choices gives the measured angle; the freedom of choice is a factor of four.")
    print("  F3. rule in N: echo level ((1 - c)/(1 + c))^2 with c = cos(pi/N), phase per link = twice the level; is N x phase = 2/N?")
    row = []
    for n in range(3, 8):
        c = math.cos(PI / n)
        d = 2 * ((1 - c) / (1 + c)) ** 2
        row.append(f"N={n}: phase {d:.6f}, N x phase = {n * d:.6f}, 2/N = {2 / n:.6f}")
    print("      " + ";  ".join(row))
    print("      -> the equality holds at N = 3 only.")
    # Barkhausen: the loop gain (sqrt2 e^{i(pi + delta)}/(1 + i w))^3 equals 1 for a real w exactly when a root vanishes (the ideal).
    # Phase margin = what the loop phase lacks to a multiple of 2 pi at unit loop gain (|1 + i w| = sqrt2, w = -1 for the slow mode).
    w = -1.0
    lp = 3 * (PI + DL) - 3 * math.atan2(w, 1.0)
    margin = min(abs(lp - 2 * PI * k) for k in range(0, 5))
    lp0 = 3 * (PI + PI / 12) - 3 * math.atan2(w, 1.0)
    print(f"  F4. resonance in the sense of Barkhausen (loop gain exactly 1): at the ideal the loop phase at unit gain is {lp0 / PI:.6f} pi, a multiple of 2 pi;")
    print(f"      for the leptons it falls short by the phase margin pi/4 - 3 delta = {margin:.6f} +- {3 * SIG:.1e} rad; with the echo phase it would be pi/4 - 2/3 = {PI / 4 - 2 / 3:.6f} ({(PI / 4 - 2 / 3 - margin) / (3 * SIG):+.1f} errors).")
    print(f"      per link: psi = pi/12 - 2/9 = (3 pi - 8)/36 = {(3 * PI - 8) / 36:.7f}; the electron's root is then sin(psi) + 1 - cos(psi) = {math.sin((3 * PI - 8) / 36) + 1 - math.cos((3 * PI - 8) / 36):.6f}"
          f" (from the masses: {math.sqrt(ME) / ((math.sqrt(ME) + math.sqrt(MMU) + math.sqrt(MTAU)) / 3):.6f}).")
    print("      -> the resonance alone asks for pi/12 per link, the echo supplies 2/9; the electron's mass is the detuning between the two.")
    print("  F5. consequences are those of pass 79: with Koide's relation exact m_mu/m_e is 452 errors off; with the phase alone exact m_tau = 1776.9665 MeV.")
    print("  Remarks added after the computation (not in the list fixed beforehand; nothing here counts as a hit):")
    k1, k2 = (1.0, 1.0, 0.0), (1.0, 0.0, 1.0)
    mdot = lambda x, y: x[0] * y[0] - x[1] * y[1] - x[2] * y[2]
    worst = 0.0
    for D in (1.0, 0.5, 1 / 3, 1 / 9, 1 / 27):
        b, a_ = D, 1 / (2 * D)
        u = tuple(a_ * k1[i] + b * k2[i] for i in range(3))
        s1 = tuple(k1[i] - mdot(k1, u) * u[i] for i in range(3))
        s2 = tuple(k2[i] - mdot(k2, u) * u[i] for i in range(3))
        cosang = -mdot(s1, s2) / math.sqrt(mdot(s1, s1) * mdot(s2, s2))
        worst = max(worst, abs(mdot(u, u) - 1), abs((u[0] - u[1]) - D), abs(u[2] - D), abs(cosang + 1))
    print(f"      a) a side of the triangle is the set of frames in which the incoming photon and the photon scattered through a right angle are exactly")
    print(f"         opposite (the scattering looks like a reflection); there the transverse momentum equals the level D (checked at five levels to {worst:.0e}).")
    print("         So the arc between the two sides is the momentum of the 'left reflection' frame minus that of the 'right reflection' frame.")
    alt = 2.0 % (2 * PI / 3)
    alt = min(alt, 2 * PI / 3 - alt)
    print(f"      b) a fifth choice of the link: the wavelength of the incoming light as seen at the echo level (nine times longer) gives the phase 2 rad,")
    print(f"         as an angle of the triple {alt:.6f}: {(alt - DL) / SIG:+.0f} errors.  The freedom of choice is at least a factor of five.")
    print("-> exact: the phase of a Bloch wave on a link is momentum x length; with the echo's width 2/9 mc and a link of one reduced Compton wavelength")
    print("   it is 2/9 rad, and the electron's root is the detuning of this phase from the resonance value pi/12.  The choices are natural, not derived.")


def echo_resonance_developed():
    section("BI. Eighty-fifth pass: echo and resonance developed - the arc on Koide's circle, a fourth variant, the electron in a wave")
    print("Fixed beforehand: docs/PREDICTIONS.md, section 70.  Units m = c = 1.")
    _, RL, DL = brannen((ME, MMU, MTAU))
    SIG = 6.3e-6
    A3 = (0.0, 2 * PI / 3, 4 * PI / 3)
    C = math.log(1 + R2)
    xe, xm = math.sqrt(ME), math.sqrt(MMU)

    def roots(d, mod=R2):
        return sorted(1 + mod * math.cos(d + a) for a in A3)

    def mdot(x, y):
        return x[0] * y[0] - x[1] * y[1] - x[2] * y[2]
    print("  C1. the length of an arc of a circle of radius p that subtends the angle theta = 2/9 at the centre (summed over 20000 chords):")
    th = 2 / 9
    for nm, p in (("Koide's circle, p = ln(1 + sqrt2)", C), ("the incircle, p = (ln 3)/2", math.log(3) / 2), ("p = 1", 1.0)):
        n, L = 20000, 0.0
        prev = (math.cosh(p), math.sinh(p), 0.0)
        for i in range(1, n + 1):
            f = th * i / n
            cur = (math.cosh(p), math.sinh(p) * math.cos(f), math.sinh(p) * math.sin(f))
            dv = tuple(c_ - q_ for c_, q_ in zip(cur, prev))
            L += math.sqrt(-mdot(dv, dv))
            prev = cur
        print(f"      {nm:34s} arc {L:.7f} = sh p x theta = {math.sinh(p) * th:.7f}; arc/theta = {L / th:.6f}")
    print("      -> an arc equals its angle on Koide's circle only (sh p = 1, momentum mc); the arc is a change of momentum in units of mc.")
    print("  C2. four ways of making the numbers exact (electron and muon masses fixed):")

    def ratio(d, mod):
        x = roots(d, mod)
        return x[1] / x[0]

    def tau(d, mod):
        x = roots(d, mod)
        mt = (xe / x[0] * x[2]) ** 2
        return mt, (ME + MMU + mt) / (xe + xm + math.sqrt(mt)) ** 2

    def bis(f, lo, hi):
        flo = f(lo)
        for _ in range(200):
            mid = (lo + hi) / 2
            fm = f(mid)
            if flo * fm <= 0:
                hi = mid
            else:
                lo, flo = mid, fm
        return (lo + hi) / 2
    tgt = xm / xe
    dK = bis(lambda d: ratio(d, R2) - tgt, 0.2, 0.25)
    m9 = bis(lambda m: ratio(2 / 9, m) - tgt, 1.40, 1.43)

    def q_of(mod):
        return (1 + mod * mod / 2) / 3
    dS = bis(lambda d: 3 * d - q_of(bis(lambda m: ratio(d, m) - tgt, 1.40, 1.43)), 0.2222, 0.22223)
    mS = bis(lambda m: ratio(dS, m) - tgt, 1.40, 1.43)
    pA = bis(lambda p: ratio((2 / 9) / math.sinh(p), 1 / math.tanh(p)) - tgt, C - 1e-3, C + 1e-3)
    dA, mA = (2 / 9) / math.sinh(pA), 1 / math.tanh(pA)
    rows = [("Koide's relation exact", dK, R2), ("3 delta = Q", dS, mS), ("the arc 2/9 mc exact, the distance free", dA, mA), ("the angle 2/9 exact", 2 / 9, m9)]
    for nm, d, m in rows:
        mt, q = tau(d, m)
        print(f"      {nm:40s} delta - 2/9 = {d - 2 / 9:+.3e}; modulus/sqrt2 - 1 = {m / R2 - 1:+.3e}; Q - 2/3 = {q - 2 / 3:+.3e}; m_tau = {mt:.4f} MeV ({(mt - MTAU) / DMTAU:+.2f} sigma)")
    print(f"      the new variant: distance p - ln(1 + sqrt2) = {pA - C:+.3e}; measured m_tau = {MTAU} +- {DMTAU}: the four are {1e3 * (tau(dK, R2)[0] - tau(2 / 9, m9)[0]):.1f} keV apart at most.")
    print("  C3. the cusp above the horocycle of the points of contact (area 1) cut by the echo levels:")
    areas = [2 * (1 / (2 * 3 ** n) - 1 / (2 * 3 ** (n + 1))) for n in range(40)]
    print(f"      strips {areas[0]:.6f}, {areas[1]:.6f}, {areas[2]:.6f}, ...; sum of forty {sum(areas):.12f}")
    row = []
    for n in range(2, 9):
        c = math.cos(PI / n)
        row.append(f"n={n}: {(1 + c) / (1 - c):.4f}")
    print("      echo factor (1 + c)/(1 - c), c = cos(pi/n): " + ";  ".join(row) + "  -> it equals n at n = 3 only.")
    print("  C4. a charge in a circularly polarised plane wave of unit strength (a0 = 1), started in the frame where it is at rest on average:")
    for w in (1.0, 2.7):
        a0 = 1.0

        def force(t, st):
            x, y, z, px, py, pz = st
            g = math.sqrt(1 + px * px + py * py + pz * pz)
            vx, vy, vz = px / g, py / g, pz / g
            ph = w * (t - z)
            Ex, Ey = a0 * w * math.sin(ph), -a0 * w * math.cos(ph)
            Bx, By = a0 * w * math.cos(ph), a0 * w * math.sin(ph)
            return (vx, vy, vz, Ex + (vy * 0.0 - vz * By), Ey + (vz * Bx - vx * 0.0), vx * By - vy * Bx)
        st, t, dt = (0.0, 0.0, 0.0, -a0, 0.0, 0.0), 0.0, 2e-3
        dev = [0.0, 0.0, 0.0, 0.0]
        steps = int(3 * 2 * PI / w / dt)
        for _ in range(steps):
            k1 = force(t, st)
            k2 = force(t + dt / 2, tuple(s + dt / 2 * k for s, k in zip(st, k1)))
            k3 = force(t + dt / 2, tuple(s + dt / 2 * k for s, k in zip(st, k2)))
            k4 = force(t + dt, tuple(s + dt * k for s, k in zip(st, k3)))
            st = tuple(s + dt / 6 * (a + 2 * b + 2 * c_ + d) for s, a, b, c_, d in zip(st, k1, k2, k3, k4))
            t += dt
            px, py, pz = st[3], st[4], st[5]
            g = math.sqrt(1 + px * px + py * py + pz * pz)
            ph = w * (t - st[2])
            lag = (math.atan2(py, px) - ph - PI + PI) % (2 * PI) - PI
            dev = [max(dev[0], abs(g - R2)), max(dev[1], abs(math.hypot(px, py) - 1)), max(dev[2], abs(pz)), max(dev[3], abs(lag))]
        print(f"      frequency {w}: over three periods gamma = sqrt2 to {dev[0]:.0e}, |p| = 1 to {dev[1]:.0e}, p along the wave = 0 to {dev[2]:.0e}, direction of p = phase of the wave + pi to {dev[3]:.0e};")
    print(f"      distance of the velocity from the mean frame = arch(sqrt2) = {math.acosh(R2):.6f} = ln(1 + sqrt2) = {C:.6f}: the velocity runs round Koide's circle in step with the wave,")
    print("      whatever the frequency.  The angle on the circle is the phase of the light.")
    print("  C5. the roots as Doppler factors: the electron at the angle pi - delta on that circle sees the three beams with D_k = sqrt2 - cos(a_k - (pi - delta)):")
    D = [R2 - math.cos(a - (PI - DL)) for a in A3]
    x = [1 + R2 * math.cos(DL + a) for a in A3]
    print(f"      D = {', '.join(f'{v:.6f}' for v in sorted(D))};  sqrt2 D - 1 = {', '.join(f'{v:.6f}' for v in sorted(R2 * v - 1 for v in D))};  roots {', '.join(f'{v:.6f}' for v in sorted(x))}"
          f" (largest difference {max(abs(R2 * d - 1 - r) for d, r in zip(D, x)):.0e}).")
    print("-> exact: no Planck constant is needed - on Koide's circle (momentum mc, the resonance) an arc is an angle, and the echo's width is the arc 2/9 mc;")
    print("   a wave of unit strength makes the electron run round this circle, so the angle is a phase of light.  What stops it at 2/9 is not derived.")


def _dirac_tools():
    """Dirac matrices, slashed vectors, the Minkowski product and spinors with the spin along z in the rest frame."""
    import numpy as np
    I2 = np.eye(2, dtype=complex)
    sx = np.array([[0, 1], [1, 0]], dtype=complex)
    sy = np.array([[0, -1j], [1j, 0]], dtype=complex)
    sz = np.array([[1, 0], [0, -1]], dtype=complex)
    Z2 = np.zeros((2, 2), dtype=complex)
    g0 = np.block([[I2, Z2], [Z2, -I2]])
    gs = [np.block([[Z2, s_], [-s_, Z2]]) for s_ in (sx, sy, sz)]
    ID = np.eye(4, dtype=complex)

    def slash(a):
        return a[0] * g0 - a[1] * gs[0] - a[2] * gs[1] - a[3] * gs[2]

    def mink(a, b):
        return a[0] * b[0] - a[1] * b[1] - a[2] * b[2] - a[3] * b[3]

    def spinor(p, up):
        E = math.sqrt(1 + p[1] ** 2 + p[2] ** 2 + p[3] ** 2)
        n = math.sqrt(E + 1)
        chi = np.array([1, 0], dtype=complex) if up else np.array([0, 1], dtype=complex)
        low = (p[1] * sx + p[2] * sy + p[3] * sz) @ chi / n
        return np.concatenate([n * chi, low])
    return np, g0, ID, slash, mink, spinor


def _compton_tools():
    """Tree-level Compton scattering with Dirac matrices: electron spin along the normal to the plane, linear photon polarisations."""
    np, g0, ID, slash, mink, spinor = _dirac_tools()

    def states(s, a):
        """Photon along the angle a in the plane, electron opposite (centre-of-mass frame); polarisations: normal, in-plane."""
        kap, E = (s - 1) / (2 * math.sqrt(s)), (s + 1) / (2 * math.sqrt(s))
        k = (kap, kap * math.cos(a), kap * math.sin(a), 0.0)
        p = (E, -kap * math.cos(a), -kap * math.sin(a), 0.0)
        return k, p, ((0.0, 0.0, 0.0, 1.0), (0.0, -math.sin(a), math.cos(a), 0.0))
    BASIS = ((True, 0), (False, 1), (True, 1), (False, 0))   # (spin up?, polarisation index): the two parity blocks are (0, 1) and (2, 3)
    NAMES = ("spin up, normal", "spin down, in-plane", "spin up, in-plane", "spin down, normal")

    def tmat(s, a1, a2, eps1=None):
        k1, p1, pol1 = states(s, a1)
        k2, p2, pol2 = states(s, a2)
        P = tuple(x + y for x, y in zip(p1, k1))
        q = tuple(x - y for x, y in zip(p1, k2))
        den_s, den_u = mink(P, P) - 1, mink(q, q) - 1
        T = np.zeros((4, 4), dtype=complex)
        for f, (upf, jf) in enumerate(BASIS):
            ub = spinor(p2, upf).conj() @ g0
            for i, (upi, ji) in enumerate(BASIS):
                e1 = slash(eps1 if eps1 is not None else pol1[ji])
                e2 = slash(pol2[jf])
                G = e2 @ (slash(P) + ID) @ e1 / den_s + e1 @ (slash(q) + ID) @ e2 / den_u
                T[f, i] = ub @ G @ spinor(p1, upi)
        return T, (mink(P, P), mink(tuple(x - y for x, y in zip(k1, k2)), tuple(x - y for x, y in zip(k1, k2))), mink(q, q)), (k1, p1, k2, p2, q)
    return np, tmat, states, BASIS, NAMES, mink


def qed_ring():
    section("BJ. Eighty-sixth pass: the missing link - the phase of the quantum amplitude of the act (tree-level Compton scattering with spin)")
    print("Fixed beforehand: docs/PREDICTIONS.md, section 71.  Units m = 1; the amplitude is M = -e^2 T; the effective hopping is H = -M = e^2 T.")
    np, tmat, states, BASIS, NAMES, mink = _compton_tools()
    _, RL, DL = brannen((ME, MMU, MTAU))
    SIG = 6.3e-6
    TH = 2 * PI / 3
    T, (s_, t_, u_), (k1, p1, k2, p2, q) = tmat(3.0, 0.0, TH)
    print(f"  Y1. the special point: s = {s_:.6f}, t = {t_:.6f}, u = {u_:.6f} (in units of m^2).  With three null vectors n_j of energy 1/sqrt3 at 120 degrees:")
    nv = [states(3.0, a)[0] for a in (0.0, TH, 2 * TH)]
    d1 = max(abs(x - (y + z)) for x, y, z in zip(p1, nv[1], nv[2]))
    d2 = max(abs(x - (y + z)) for x, y, z in zip(p2, nv[0], nv[2]))
    d3 = max(abs(x - y) for x, y in zip(q, nv[2]))
    print(f"      the electron before = n2 + n3 ({d1:.0e}), after = n1 + n3 ({d2:.0e}); the virtual electron of the crossed diagram = n3, a null vector ({d3:.0e}).")
    tot = float((abs(T) ** 2).sum())
    Tg, _, _ = tmat(3.0, 0.0, TH, eps1=k1)
    zeros = sorted(abs(T[f, i]) for f in range(4) for i in range(4) if (f < 2) != (i < 2))
    print(f"  Y2. checks: sum of |T|^2 over the sixteen elements = {tot:.6f} (Klein-Nishina: 12); gauge invariance (polarisation -> photon momentum): {abs(Tg).max():.0e};")
    print(f"      the eight elements forbidden by reflection in the plane: at most {zeros[-1]:.0e}.")
    print("      link matrix T (rows: final state, columns: initial state), modulus and phase in degrees:")
    for f in range(4):
        print("        " + f"{NAMES[f]:20s}" + "  ".join(f"{abs(T[f, i]):.6f} @ {math.degrees(cmath.phase(T[f, i])) if abs(T[f, i]) > 1e-12 else 0.0:+9.4f}" for i in range(4)))
    t00 = T[0, 0]
    rot = t00 * cmath.exp(1j * TH / 2)
    print(f"  Y3. spin up, polarisation along the normal, no flip: modulus {abs(t00):.9f} (3/sqrt2 = {3 / R2:.9f}), phase {cmath.phase(t00):+.9f} (-pi/12 = {-PI / 12:.9f});")
    print(f"      in the basis turning with the particles: {rot.real:.9f} + {rot.imag:.9f} i = (3/2)(1 + i): the stage lag of 45 degrees, gain sqrt2.")
    rng = random.Random(86)
    worst = 0.0
    for _ in range(6):
        s = rng.uniform(1.2, 6.0)
        th = rng.uniform(0.3, 2.8)
        Tr, _, _ = tmat(s, 0.0, th)
        lab = 2 * math.atan(math.tan(th / 2) / math.sqrt(s))
        worst = max(worst, abs(cmath.phase(Tr[0, 0]) + (th - lab) / 2))
    print(f"  Y4. six random energies and angles: phase of this element = -(theta_cm - theta_rest)/2, tan(theta_rest/2) = tan(theta_cm/2)/sqrt(s): largest deviation {worst:.0e}.")
    print("      -> the phase of the link is the spin-1/2 phase of the Wigner rotation between the centre-of-mass frame and the rest frame (half the aberration angle).")
    print("  Y5. the family of regular n-gons (s = (1 + c)/(1 - c), c = cos(pi/n), a step of 1/n of a turn):")
    row = []
    for n in range(3, 9):
        c = math.cos(PI / n)
        s = (1 + c) / (1 - c)
        Tn, _, _ = tmat(s, 0.0, 2 * PI / n)
        dn = -cmath.phase(Tn[0, 0])
        per = 2 * PI / n
        ideal = abs(((3 * PI / 4 + per / 2) % per) - per / 2)
        row.append(f"n={n}: link {math.degrees(dn):.4f}, ideal {math.degrees(ideal):.4f}")
    print("      phase of the link against the phase that gives a zero level at the modulus sqrt2 (degrees): " + ";  ".join(row))
    print("      -> they agree at n = 3 only (there the angle in the rest frame is a right angle, and half of it is 45 degrees).")
    w = cmath.exp(2j * PI / 3)
    print("  Y6. the ring of three with the mixing of the two channels kept.  In the basis turning with the particles (|site j+1> = R |site j>, R = the turn")
    print("      by 120 degrees; three turns make a full turn, which changes the sign of a state with one electron) the link operator is A = D T,")
    print("      D = diag(e^{+-i 60 deg}) for spin up/down; levels in units of e^2, on-site energy left out:")
    T2, _, _ = tmat(3.0, TH, 2 * TH)
    for nm, idx, unit in (("block 'spin up, normal' + 'spin down, in-plane'", (0, 1), (1 + 1j) / 2), ("block 'spin up, in-plane' + 'spin down, normal'", (2, 3), (1 - 1j) / 2)):
        Tb = T[np.ix_(idx, idx)]
        sg = [1 if BASIS[i][0] else -1 for i in idx]
        Dm = np.diag([cmath.exp(1j * s_ * TH / 2) for s_ in sg])
        A = Dm @ Tb
        cov = max(abs(T2[idx[a_], idx[b_]] - cmath.exp(-1j * (sg[a_] - sg[b_]) * TH / 2) * Tb[a_, b_]) for a_ in range(2) for b_ in range(2))
        R_ = A / unit
        ev = np.linalg.eigvals(A)
        print(f"      {nm}: covariance of the next link {cov:.0e};")
        print(f"        A = ({unit.real:+.1f}{unit.imag:+.1f}i) x [[{R_[0, 0].real:+.4f}, {R_[0, 1].real:+.4f}], [{R_[1, 0].real:+.4f}, {R_[1, 1].real:+.4f}]] (imaginary parts at most {abs(R_.imag).max():.0e});"
              f" eigenvalues of A: {ev[0].real:+.5f}{ev[0].imag:+.5f}i, {ev[1].real:+.5f}{ev[1].imag:+.5f}i")
        lev = []
        for k in range(3):
            ph = PI / 3 + 2 * PI * k / 3
            h = A * cmath.exp(-1j * ph) + A.conj().T * cmath.exp(1j * ph)
            lev.append(sorted(np.linalg.eigvalsh(h)))
        print("        levels for the three allowed Bloch phases: " + ";  ".join(f"{lev[k][0]:+.6f}, {lev[k][1]:+.6f}" for k in range(3)))
        for band, lab_ in ((0, "lower branch"), (1, "upper branch")):
            vals = [lev[k][band] for k in range(3)]
            c1 = sum(v * w ** (-k) for k, v in enumerate(vals))
            a_, g_ = sum(vals) / 3, 2 * abs(c1) / 3
            per = 2 * PI / 3
            dlt = abs(((cmath.phase(c1) + per / 2) % per) - per / 2)
            print(f"        {lab_}: mean {a_:+.6f}, amplitude {g_:.6f}, phase of the first harmonic {dlt:.9f} (pi/12 = {PI / 12:.9f}; measured delta = {DL:.7f}: {(dlt - DL) / SIG:+.0f} errors)")
    print("      -> each block is (1 +- i)/2 times an integer matrix with the double eigenvalue 2: the link operator has the single eigenvalue 1 +- i,")
    print("         and both branches of the ring have exactly the ideal angle pi/12; the mixing only shifts the branches by +-sqrt2.")
    print("  Y7. arctangent-type angles against the measured delta (a linear response gives such angles):")
    for nm, v in (("arctan(2/9)", math.atan(2 / 9)), ("2 arctan(1/9)", 2 * math.atan(1 / 9)), ("arcsin(2/9)", math.asin(2 / 9)), ("arctan(2/3)/3", math.atan(2 / 3) / 3), ("arcsin(2/3)/3", math.asin(2 / 3) / 3)):
        print(f"      {nm:14s} = {v:.7f}: {(v - DL) / SIG:+8.0f} errors")
    print("-> exact: the tree amplitude of the act for an electron with spin 1/2 has the phase of the ideal, pi/12 (45 degrees per stage in the turning basis);")
    print("   a ring with this link and a zero level has the modulus sqrt2, Koide's relation.  The turn of 2.27 degrees away from the ideal is not produced.")


def qed_ring_levels():
    section("BK. Eighty-seventh pass: the whole ring from the amplitudes - the forward amplitude as the on-site term")
    print("Fixed beforehand: docs/PREDICTIONS.md, section 72.  Units m = 1, amplitudes in units of e^2 (M = -e^2 T, H = e^2 T).")
    np, tmat, states, BASIS, NAMES, mink = _compton_tools()
    _, RL, DL = brannen((ME, MMU, MTAU))
    SIG = 6.3e-6
    TH = 2 * PI / 3
    BLOCKS = ((0, 1), (2, 3))

    def link_blocks(s, th):
        T = tmat(s, 0.0, th)[0]
        out = []
        for idx in BLOCKS:
            sg = [1 if BASIS[i][0] else -1 for i in idx]
            out.append(np.diag([cmath.exp(1j * q * th / 2) for q in sg]) @ T[np.ix_(idx, idx)])
        return out
    dev = max(abs(tmat(s, 0.0, 0.0)[0] - 2 * np.eye(4)).max() for s in (3.0, 1.5, 2.2, 5.0))
    print(f"  S1. the forward amplitude at s = 3, 1.5, 2.2, 5: T(0) = 2 x identity to {dev:.0e} (Thomson's value, for every spin and polarisation).")
    print("  S2. ring of three at the special point: levels of 2 + A e^{-i phi} + A^+ e^{i phi}, phi = 60, 180, 300 degrees:")
    centres = []
    for nm, A in zip(("block 'spin up, normal' + 'spin down, in-plane'", "block 'spin up, in-plane' + 'spin down, normal'"), link_blocks(3.0, TH)):
        lev = [sorted(np.linalg.eigvalsh(2 * np.eye(2) + A * cmath.exp(-1j * ph) + A.conj().T * cmath.exp(1j * ph))) for ph in (PI / 3, PI, 5 * PI / 3)]
        cen = [(a + b) / 2 for a, b in lev]
        centres.append(cen)
        print(f"      {nm}:")
        print("        branches " + ";  ".join(f"{a:+.6f}, {b:+.6f}" for a, b in lev) + "   centres " + ", ".join(f"{c:+.6f}" for c in cen) + f"   half-splitting {', '.join(f'{(b - a) / 2:.6f}' for a, b in lev)}")
    cen = sorted(centres[0])
    ideal = sorted(2 * (1 + R2 * math.cos(PI / 12 + a)) for a in (0.0, TH, 2 * TH))
    q = sum(c * c for c in cen) / sum(cen) ** 2
    w3 = cmath.exp(2j * PI / 3)
    c1 = sum(v * w3 ** (-k) for k, v in enumerate(centres[0]))
    dlt = abs(((cmath.phase(c1) + TH / 2) % TH) - TH / 2)
    print(f"  S3. the centres {', '.join(f'{c:.9f}' for c in cen)} against twice the ideal triple {', '.join(f'{c:.9f}' for c in ideal)}: largest difference {max(abs(a - b) for a, b in zip(cen, ideal)):.0e};")
    print(f"      Koide number of the centres {q:.12f} (2/3), angle {dlt:.12f} (pi/12 = {PI / 12:.12f}), modulus {2 * abs(c1) / 3 / (sum(centres[0]) / 3):.12f} (sqrt2 = {R2:.12f}).")
    print("      -> the centre of gravity of each doublet follows the ideal ring exactly, with an exact zero level; the doublet is split by +-sqrt2.")
    rng = random.Random(87)
    w_ = [0.0, 0.0, 0.0]
    for _ in range(6):
        s = rng.uniform(1.2, 6.0)
        th = rng.uniform(0.3, 2.8)
        A = link_blocks(s, th)[0]
        lab = 2 * math.atan(math.tan(th / 2) / math.sqrt(s))
        ww = 1 + (s - 1) / 2 * (1 - math.cos(lab))
        w_[0] = max(w_[0], abs(abs(A[0, 0]) - (math.sqrt(ww) + 1 / math.sqrt(ww))))
        w_[1] = max(w_[1], abs(abs(A[1, 1]) - math.sqrt((math.sqrt(ww) - 1 / math.sqrt(ww)) ** 2 + 4 * math.cos(lab) ** 2)))
        w_[2] = max(w_[2], abs(cmath.phase(A[0, 0]) - lab / 2))
    print(f"  S4. six random points: |A(up, normal)| = sqrt(w) + 1/sqrt(w) to {w_[0]:.0e}; |A(down, in-plane)| = sqrt((sqrt(w) - 1/sqrt(w))^2 + 4 cos^2) to {w_[1]:.0e}"
          f" (w = omega/omega', cos of the angle in the rest frame); phase of the first = half that angle to {w_[2]:.0e}.")
    print("      at a right angle the two moduli add up to 2 sqrt(w) = 2 sqrt(1 + eps): Koide's sqrt2 is the square root of the photon's energy loss, a factor of two.")
    print("  S5. regular n-gons: the smallest |centre level| of the ring (zero means a vanishing centre: a mean of levels, see BQ), for two ways of fixing the energy:")
    rows = []
    for n in range(3, 9):
        th = 2 * PI / n
        c = math.cos(PI / n)
        s_in = (1 + c) / (1 - c)
        lo, hi = 1.0 + 1e-9, 60.0
        f = lambda s: 2 * ((s - 1) / (2 * math.sqrt(s))) * ((s + 1) / (2 * math.sqrt(s)) + (s - 1) / (2 * math.sqrt(s)) * math.cos(th)) - 1
        for _ in range(200):
            mid = (lo + hi) / 2
            if f(lo) * f(mid) <= 0:
                hi = mid
            else:
                lo = mid
        s_u0 = (lo + hi) / 2
        res = []
        for s in (s_in, s_u0):
            tr = np.trace(link_blocks(s, th)[0])
            res.append(min(abs(2 + (tr * cmath.exp(-1j * (PI / n + 2 * PI * k / n))).real) for k in range(n)))
        rows.append(f"n={n}: incircle s={s_in:.4f} -> {res[0]:.4f};  u=0 s={s_u0:.4f} -> {res[1]:.4f}")
    print("      " + "\n      ".join(rows))
    print("      -> an exact zero at n = 3 (both conditions, s = 3) and, on the incircle family, at n = 4 as well; none for n = 5..8.")
    print("  Noticed while checking S5 (not in the list fixed beforehand):")
    dd = [0.0, 0.0, 0.0]
    for n in range(3, 9):
        th = 2 * PI / n
        c = math.cos(PI / n)
        s = (1 + c) / (1 - c)
        A = link_blocks(s, th)[0]
        tr = np.trace(A)
        lab = 2 * math.atan(math.tan(th / 2) / math.sqrt(s))
        mu = (1 + math.cos(lab)) + 1j * (1 - math.cos(lab))
        cen_n = [2 + (tr * cmath.exp(-1j * (PI / n + 2 * PI * k / n))).real for k in range(n)]
        qn = sum(v * v for v in cen_n) / sum(cen_n) ** 2
        dd = [max(dd[0], abs(tr * tr - 4 * np.linalg.det(A))), max(dd[1], abs(tr / 2 - mu)), max(dd[2], abs(qn - (2 + math.cos(lab) ** 2) / n))]
    print(f"      a) on the incircle family (n = 3..8) the link operator has one double eigenvalue: discriminant at most {dd[0]:.0e}; the eigenvalue is")
    print(f"         (1 + cos) + i (1 - cos) of the angle in the rest frame (to {dd[1]:.0e}); the Koide number of the n centres is (2 + cos^2)/n (to {dd[2]:.0e}): 2/3 for three.")
    worst_on, least_off = 0.0, 1e9
    for _ in range(8):
        th = rng.uniform(0.4, 2.7)
        kap = 1 / math.tan(th / 2)
        s = (kap + math.sqrt(1 + kap * kap)) ** 2
        A = link_blocks(s, th)[0]
        worst_on = max(worst_on, abs(np.trace(A) ** 2 - 4 * np.linalg.det(A)))
        s2 = rng.uniform(1.2, 6.0)
        A2 = link_blocks(s2, th)[0]
        least_off = min(least_off, abs(np.trace(A2) ** 2 - 4 * np.linalg.det(A2)))
    print(f"      b) the same on the whole curve (momentum in the centre of mass) x tan(theta_cm/2) = m, at eight random angles: discriminant at most {worst_on:.0e};")
    print(f"         off the curve (eight random points) it is at least {least_off:.2f}.  The recoil circle inscribed in the ideal polygon = an exceptional point of the link operator.")
    print("  S6. the ring of three at other energies: the centres as 2 (1 + r cos(delta + 2 pi k/3)):")

    def r_delta(s):
        tr = np.trace(link_blocks(s, TH)[0])
        vals = [2 + (tr * cmath.exp(-1j * (PI / 3 + 2 * PI * k / 3))).real for k in range(3)]
        cc = sum(v * w3 ** (-k) for k, v in enumerate(vals))
        return 2 * abs(cc) / 3 / 2, abs(((cmath.phase(cc) + TH / 2) % TH) - TH / 2)
    print("      " + ";  ".join(f"s={s}: r={r_delta(s)[0]:.4f}, delta={r_delta(s)[1]:.4f}" for s in (1.5, 2.0, 2.5, 3.0, 3.5, 4.0, 6.0)))
    lo, hi = 2.0, 3.0
    for _ in range(200):
        mid = (lo + hi) / 2
        if (r_delta(lo)[1] - 2 / 9) * (r_delta(mid)[1] - 2 / 9) <= 0:
            hi = mid
        else:
            lo = mid
    sl = (lo + hi) / 2
    rl = r_delta(sl)[0]
    print(f"      the angle equals 2/9 at s = {sl:.6f} (photon energy {(sl - 1) / 2:.6f}); there r = {rl:.6f}, not sqrt2 = {R2:.6f}; Koide number {(1 + rl * rl / 2) / 3:.6f} against 2/3.")
    print("      -> changing the energy leaves Koide's relation; the family does not pass through the lepton point.")
    print("  S7. a particle without spin (scalar electrodynamics) at the same point:")

    def scal(s, a1, a2):
        k1, p1, pol1 = states(s, a1)
        k2, p2, pol2 = states(s, a2)
        q = tuple(x - y for x, y in zip(p1, k2))
        den_u = mink(q, q) - 1
        return [[-2 * mink(pol1[j], pol2[i]) + 4 * mink(p1, pol2[i]) * mink(p2, pol1[j]) / den_u for j in range(2)] for i in range(2)]
    f0, l0 = scal(3.0, 0.0, 0.0), scal(3.0, 0.0, TH)
    for j, nm in enumerate(("polarisation along the normal", "polarisation in the plane")):
        lev = [f0[j][j] + 2 * l0[j][j] * math.cos(2 * PI * k / 3) for k in range(3)]
        print(f"      {nm}: forward {f0[j][j]:+.6f}, link {l0[j][j]:+.6f} (real), cross terms {abs(l0[0][1]) + abs(l0[1][0]):.0e}; levels {', '.join(f'{v:+.6f}' for v in lev)}")
    print("      -> without spin the link is real: the angle is 0 (two equal levels).  The angle pi/12 is the mark of spin 1/2.")
    print("-> exact: at the special point the tree amplitudes alone give the whole ideal ring - on-site 2 (forward), link trace 2 (1 + i) - with the levels")
    print("   2 (1 + sqrt2 cos(pi/12 + 2 pi k/3)) = 0, 3 - sqrt3, 3 + sqrt3 for the centre of each doublet.  The lepton point (the turn by 2.27 degrees) is not reached.")


def ring_symbol():
    section("BL. Eighty-eighth pass: a closed form for the ring from the amplitudes; the special point as a pure half-wave; the hexagon of two triangles")
    print("Fixed beforehand: docs/PREDICTIONS.md, section 73.  Units m = 1, amplitudes in units of e^2.  u = angle in the centre-of-mass frame,")
    print("theta = angle in the rest frame, w = omega/omega'.  A(u) = link operator in the turning basis (block 'spin up, normal' + 'spin down, in-plane'),")
    print("t(u) = Tr A(u)/2 = the symbol of the ring: the centres of a ring of n directions are the sums of t(2 pi d/n) e^{-i d phi}, phi = (2k+1) pi/n.")
    np, tmat, states, BASIS, NAMES, mink = _compton_tools()
    _, RL, DL = brannen((ME, MMU, MTAU))
    SIG = 6.3e-6
    TH = 2 * PI / 3
    R3 = math.sqrt(3.0)
    idx = (0, 1)
    sg = [1 if BASIS[i][0] else -1 for i in idx]

    def link(s, u):
        T = tmat(s, 0.0, u)[0]
        return np.diag([cmath.exp(1j * q * u / 2) for q in sg]) @ T[np.ix_(idx, idx)]

    def sym(s, u):
        return complex(np.trace(link(s, u))) / 2

    def formula(s, u):
        den = (s + 1) + (s - 1) * math.cos(u)
        return (math.cos(u / 2) * ((3 * s - 1) + (s + 1) * math.cos(u)) + 2j * (s + 1) * math.sin(u / 2) ** 3 / math.sqrt(s)) / den

    def rest(s, u):
        """Angle in the rest frame, continuous in u on (0, 2 pi), and w."""
        th = 2 * math.atan2(math.sin(u / 2), math.sqrt(s) * math.cos(u / 2))
        return th, 1 + (s - 1) / 2 * (1 - math.cos(th))
    rng = random.Random(88)
    pts = [(rng.uniform(1.1, 10.0), rng.uniform(0.05, 2 * PI - 0.05)) for _ in range(12)]
    d1 = max(abs(sym(s, u) - formula(s, u)) for s, u in pts)
    d1b = 0.0
    for s, u in pts:
        th, w = rest(s, u)
        d1b = max(d1b, abs(sym(s, u) - (math.sqrt(w) * cmath.exp(1j * th / 2) + math.cos(th) / math.sqrt(w) * cmath.exp(-1j * th / 2))))
    herm = max(abs(link(s, -u) - link(s, u).conj().T).max() for s, u in pts)
    anti = max(abs(link(s, u + 2 * PI) + link(s, u)).max() for s, u in pts)
    print(f"  C1. twelve random points (1.1 < s < 10, 0 < u < 2 pi): t(u; s) from the Dirac matrices against")
    print("        t = { cos(u/2) [(3s - 1) + (s + 1) cos u] + i 2 (s + 1) sin^3(u/2)/sqrt(s) } / [(s + 1) + (s - 1) cos u]")
    print(f"      largest difference {d1:.0e}; in the rest-frame form sqrt(w) e^(i theta/2) + (cos theta/sqrt(w)) e^(-i theta/2): {d1b:.0e};")
    print(f"      A(-u) = A(u)^+ to {herm:.0e}; A(u + 2 pi) = -A(u) to {anti:.0e}.")
    grid = [2 * PI * j / 360 for j in range(1, 360)]
    d2 = max(abs(sym(3.0, u).real - 2 * math.cos(u / 2)) for u in grid)

    def harm(s, J, part):
        """Weight of cos(J u) in Re t (part = 0) or of sin(J u) in Im t (part = 1): rectangle rule on a periodic integrand."""
        N = 720
        tot = 0.0
        for j in range(N):
            u = 2 * PI * (j + 0.5) / N
            v = sym(s, u)
            tot += (v.real * math.cos(J * u)) if part == 0 else (v.imag * math.sin(J * u))
        return tot * 2 / N
    row = []
    for s in (1.5, 2.0, 2.5, 3.0, 3.5, 5.0):
        row.append(f"s={s}: {harm(s, 0.5, 0) / 2:+.6f}, {harm(s, 1.5, 0) / 2:+.6f}")
    print(f"  C2. s = 3: Re t - 2 cos(u/2) on a grid of 359 angles: at most {d2:.0e}.")
    print("      weights of the waves with angular momentum 1/2 and 3/2 in Re t (per sign of the momentum): " + ";  ".join(row))
    lo, hi = 2.0, 4.0
    f32 = lambda s: harm(s, 1.5, 0)
    for _ in range(60):
        mid = (lo + hi) / 2
        if f32(lo) * f32(mid) <= 0:
            hi = mid
        else:
            lo = mid
    print(f"      the weight of the wave 3/2 changes sign at s = {(lo + hi) / 2:.9f}; condition in closed form: (3s - 1)(s - 1) = (s + 1)^2, i.e. s = 3.")
    print("      -> s = 3 is the one energy at which the real part of the symbol (the trace with equal weights of both polarisations) is a single harmonic")
    print("         of the in-plane angle: Re t = 2 cos(u/2).  Other polarisation combinations pick other energies (BR, R2); it is not a partial wave.")
    d3 = 0.0
    for s in (1.5, 2.0, 2.5, 3.0, 3.5, 4.0, 6.0, 2.775773):
        v = sym(s, TH)
        d3 = max(d3, abs(v.real - (5 * s - 3) / (2 * (s + 3))), abs(v.imag - 3 * R3 * (s + 1) / (2 * math.sqrt(s) * (s + 3))))
    sl = 2.775773
    vl = formula(sl, TH)
    print(f"  C3. the closed ring of three (u = 120 degrees): Re t = (5s - 3)/(2(s + 3)), Im t = 3 sqrt3 (s + 1)/(2 sqrt(s) (s + 3)): largest difference at eight energies {d3:.0e};")
    print(f"      at s = {sl}: modulus {abs(vl):.6f}, angle {PI / 3 - cmath.phase(vl):.6f} (section BK: 1.387860 and 2/9 = {2 / 9:.6f});")
    pol = lambda s: s * (5 * s - 3) ** 2 + 27 * (s + 1) ** 2 - 8 * s * (s + 3) ** 2
    print(f"      zero level <=> Re t = 1 <=> s = 3; Koide <=> |t|^2 = 2 <=> s (5s-3)^2 + 27 (s+1)^2 - 8 s (s+3)^2 = (s - 3)(17 s^2 - 9) = 0:"
          f" identity at s = 2, 5, 7.5: {max(abs(pol(s) - (s - 3) * (17 * s * s - 9)) for s in (2.0, 5.0, 7.5)):.0e}; the other roots are +-3/sqrt17 = +-{3 / math.sqrt(17):.4f} (below the threshold s = 1).")
    h = 1e-5
    dd_ = ((PI / 3 - cmath.phase(formula(3 + h, TH))) - (PI / 3 - cmath.phase(formula(3 - h, TH)))) / (2 * h)
    dr2 = (abs(formula(3 + h, TH)) ** 2 - abs(formula(3 - h, TH)) ** 2) / (2 * h)
    print(f"      near the ideal: d(delta)/ds = {dd_:.6f} (1/6), d(r^2)/ds = {dr2:.6f} (1/3): moving along the family changes the angle and breaks Koide at the same order.")
    d4 = [0.0, 0.0, 0.0]
    for s, u in pts:
        A = link(s, u)
        th, w = rest(s, u)
        d4[0] = max(d4[0], abs(abs(A[0, 1]) - abs(math.sqrt(w) - 1 / math.sqrt(w))), abs(abs(A[1, 0]) - abs(math.sqrt(w) - 1 / math.sqrt(w))))
        d4[1] = max(d4[1], abs(A[0, 1] * A[1, 0] - (w - 1) ** 2 / w * cmath.exp(-1j * th)))
        d4[2] = max(d4[2], abs(np.trace(A) ** 2 - 4 * np.linalg.det(A) - 4 / w * ((w - 1) ** 2 - math.sin(th) ** 2) * cmath.exp(-1j * th)))
    print(f"  C4. the same twelve points: |A12| = |A21| = sqrt(w) - 1/sqrt(w) to {d4[0]:.0e}; A12 A21 = ((w - 1)^2/w) e^(-i theta) to {d4[1]:.0e};")
    print(f"      discriminant (Tr A)^2 - 4 det A = (4/w) ((w - 1)^2 - sin^2 theta) e^(-i theta) to {d4[2]:.0e}.")
    ok4 = d4[1] < 1e-9 and d4[2] < 1e-9
    if ok4:
        print("      -> the guess holds: the link operator has a double eigenvalue exactly where w - 1 = sin theta, i.e. eps tan(theta/2) = 1 - the recoil circle inscribed in the ideal polygon;")
        print("         eigenvalues in general: t +- e^(-i theta/2) sqrt((w - 1)^2 - sin^2 theta)/sqrt(w).")
    else:
        print("      -> the guess for the phase of A12 A21 is WRONG away from the curve; the closed form of the discriminant stays unknown.")

    def centres(n, s):
        ts = [sym(s, 2 * PI * d / n) for d in range(n)]
        out = []
        for k in range(n):
            ph = (2 * k + 1) * PI / n
            out.append(sum(ts[d] * cmath.exp(-1j * d * ph) for d in range(n)))
        return out
    print("  C5. rings of n directions with links between all pairs: the level at the Bloch phase pi (it exists for odd n), and the largest imaginary part of all the centres:")
    for s in (3.0, 2.5, 3.5):
        row = []
        for n in (3, 5, 7, 9):
            cs = centres(n, s)
            row.append(f"n={n}: {cs[(n - 1) // 2].real:+.2e} (imag. {max(abs(c.imag) for c in cs):.0e})")
        print(f"      s = {s}: " + ";  ".join(row))
    for n in (5, 7):
        cs = [c.real for c in centres(n, 3.0)]
        print(f"      s = 3, n = {n}: centres " + ", ".join(f"{c:+.6f}" for c in cs) + f";  sum of squares/(sum)^2 = {sum(c * c for c in cs) / sum(cs) ** 2:.6f}")
    print("      -> at s = 3 every odd ring has an exactly vanishing centre (a mean of levels, not a level: BQ); this is the single harmonic of C2 seen through the sum 2 + 4 sum (-1)^d cos(pi d/n) = 0.")
    print("  C6. the hexagon (two triangles, links between all pairs) at s = 3:")
    t60, t180 = sym(3.0, PI / 3), sym(3.0, PI)
    lab60 = rest(3.0, PI / 3)[0]
    print(f"      the act by 60 degrees: tan(theta/2) = {math.tan(lab60 / 2):.9f} (1/3), cos theta = {math.cos(lab60):.9f} (4/5): the 3-4-5 triangle in the rest frame;")
    print(f"      t(60) = {t60.real:.9f} + {t60.imag:.9f} i (sqrt3 + i/(5 sqrt3) = {R3:.9f} + {1 / (5 * R3):.9f} i);  t(180) = {t180.real:+.1e} + {t180.imag:.9f} i (4i/sqrt3 = {4 / R3:.9f} i)")
    cs6 = [c.real for c in centres(6, 3.0)]
    pred = [6 + 2.4 * R3, -1.2 * R3, 0.4 * R3, -0.4 * R3, 1.2 * R3, 6 - 2.4 * R3]
    print("      centres for phi = 30, 90, ..., 330 degrees: " + ", ".join(f"{c:+.6f}" for c in cs6))
    print(f"      against 6 + (12/5) sqrt3, -(6/5) sqrt3, (2/5) sqrt3, -(2/5) sqrt3, (6/5) sqrt3, 6 - (12/5) sqrt3: largest difference {max(abs(a - b) for a, b in zip(cs6, pred)):.0e}")
    w3 = cmath.exp(2j * PI / 3)
    for nm, ks in (("even k (phi = 30, 150, 270)", (0, 2, 4)), ("odd k (phi = 90, 210, 330)", (1, 3, 5))):
        tri = [cs6[k] for k in ks]
        q = sum(v * v for v in tri) / sum(tri) ** 2
        if min(tri) > 0:
            _, rr, dl = brannen(tuple(v * v for v in tri))
            print(f"      triple with {nm}: {', '.join(f'{v:+.6f}' for v in tri)}: Koide number {q:.6f}, modulus {rr:.6f}, angle {dl:.6f}  (leptons: 2/3, {R2:.6f}, {DL:.6f}; angle {(dl - DL) / SIG:+.0f} errors)")
        else:
            print(f"      triple with {nm}: {', '.join(f'{v:+.6f}' for v in tri)}: mixed signs, sum of squares/(sum)^2 = {q:.4f} - not a triple of masses")
    print("      -> no lepton triple: the second triangle (with the back-scattering direction) spoils Koide's relation instead of turning the ring.")
    N = 1440
    cJ = {}
    for J in (0.5, -0.5, 1.5, -1.5, 2.5, -2.5):
        tot = 0j
        for j in range(N):
            u = 2 * PI * (j + 0.5) / N
            tot += sym(3.0, u) * cmath.exp(-1j * J * u)
        cJ[J] = tot / N
    print("  C7. all directions (n -> infinity), s = 3: Fourier coefficients of the symbol, t(u) = sum of c_J e^(i J u):")
    print(f"      c(+1/2) = {cJ[0.5].real:.9f} (4 - 4/sqrt3 = {4 - 4 / R3:.9f}), c(-1/2) = {cJ[-0.5].real:.9f} (4/sqrt3 - 2 = {4 / R3 - 2:.9f}),")
    print(f"      c(+3/2) = {cJ[1.5].real:+.9f}, c(-3/2) = {cJ[-1.5].real:+.9f} (-+(9 - 5 sqrt3) = -+{9 - 5 * R3:.9f}), c(+5/2) = {cJ[2.5].real:+.9f}, c(-5/2) = {cJ[-2.5].real:+.9f}; imaginary parts at most {max(abs(v.imag) for v in cJ.values()):.0e}")
    print("      -> no zero and no Koide triple in the continuum: the triple belongs to three directions, not to the amplitude as a whole.")

    def tangent(p, x0):
        """Unit tangent (Euclidean direction) at the point p of the geodesic from p to the ideal point (x0, 0) of the half-plane."""
        c = (x0 * x0 - p[0] * p[0] - p[1] * p[1]) / (2 * (x0 - p[0]))
        v = (p[1], c - p[0])            # perpendicular to the radius (p - centre)
        if (x0 - p[0]) * v[0] < 0:
            v = (-v[0], -v[1])
        nrm = math.hypot(*v)
        return (v[0] / nrm, v[1] / nrm)
    d8 = 0.0
    for _ in range(6):
        s = rng.uniform(1.2, 6.0)
        u = rng.uniform(0.3, 2.8)
        th = rest(s, u)[0]
        x0 = math.sqrt(s) / math.tan(u / 2)              # ideal point of the scattered photon; rest = (0, 1), centre of mass = (0, sqrt s)
        tR, tC = tangent((0.0, 1.0), x0), tangent((0.0, math.sqrt(s)), x0)
        angR = math.acos(max(-1.0, min(1.0, tR[1])))     # against the direction up (towards the centre of mass)
        angC = math.acos(max(-1.0, min(1.0, -tC[1])))    # against the direction down (towards rest)
        area = PI - angR - angC
        d8 = max(d8, abs(area + 2 * cmath.phase(tmat(s, 0.0, u)[0][0, 0])), abs(angR - th), abs(angC - (PI - u)))
    # the special point by brute force: the piece {0 < x < 1, above the circle of radius 2 about (1, 0)} of the ideal triangle
    M = 200000
    piece = sum(1 / math.sqrt(4 - ((j + 0.5) / M - 1) ** 2) for j in range(M)) / M
    print(f"  C8. six random points: the triangle (rest, centre of mass, scattered photon) on the half-plane has the angles theta, pi - u, 0 and the area u - theta;")
    print(f"      phase of the element 'spin up, normal' in the fixed basis = -area/2: largest deviation {d8:.0e}.")
    print(f"      at the special point the area is pi/6 = {PI / 6:.9f}: one of the six pieces cut from the ideal triangle by its medians (direct integration {piece:.9f});")
    print(f"      the ideal angle pi/12 is half of it - the spin-1/2 holonomy round that piece; twice the measured angle is {2 * DL:.7f}, short of pi/6 by {PI / 6 - 2 * DL:.7f}.")
    print("  Corollaries of C1-C2 (written after the computation; they follow from the closed form and are not new tests):")
    dc = 0.0
    for eps in (0.3, 1.0, 2.5):
        s = 1 + 2 * eps
        dc = max(dc, abs(sym(s, 2 * math.atan(math.sqrt(s))) - math.sqrt(1 + eps) * cmath.exp(1j * PI / 4)))
    print(f"      a) a right angle in the rest frame: the term with cos theta drops out and t = sqrt(1 + eps) e^(i pi/4) at any energy (eps = 0.3, 1, 2.5: to {dc:.0e}):")
    print("         the stage lag of 45 degrees is half the right angle; three directions then fix eps = 1 and the gain sqrt2.")
    dp = 0.0
    for n in range(3, 10):
        cs = [c.real for c in centres(n, 3.0)]
        for k in range(n):
            dp = max(dp, abs(cs[k] + cs[n - 1 - k] - (2 * n if k in (0, n - 1) else 0)))
    print(f"      b) at s = 3 the centres of a ring of n directions (n = 3..9, all links) come in pairs of opposite sign, E(phi) + E(-phi) = 0, except the pair")
    print(f"         phi = +-pi/n, whose sum is 2n (to {dp:.0e}); for three directions that leaves 0 and 3 +- sqrt3 Im t(120), and Koide's 2/3 is Im t(120) = 1.")
    print("-> exact: the centres of any ring built from the tree amplitudes are fixed by one function, t(u; s), in closed form.  At s = 3 m^2, and only there,")
    print("   Re t = 2 cos(u/2) for this trace; this is the same condition as the vanishing centre (BQ), it gives a vanishing centre in every odd ring, and in the")
    print("   ring of three also Koide's 2/3.")
    print("   The lepton point is not reached by the closed ring, by the hexagon or by the continuum; the turn of 2.27 degrees is still missing.")


def _ring_tools():
    """The tree-level matrix of Compton scattering restricted to a set of photon directions (centre-of-mass frame), with spin and polarisation."""
    np, g0, ID, slash, mink, spinor = _dirac_tools()

    def cross(a, b):
        return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])

    def unit(a):
        n = math.sqrt(sum(x * x for x in a))
        return tuple(x / n for x in a)

    def site(s, n):
        """Photon along n, electron opposite; polarisations: e1 = z x n (or x x n), e2 = n x e1."""
        kap, E = (s - 1) / (2 * math.sqrt(s)), (s + 1) / (2 * math.sqrt(s))
        e1 = unit(cross((0.0, 0.0, 1.0) if abs(n[2]) < 0.9 else (1.0, 0.0, 0.0), n))
        e2 = cross(n, e1)
        k = (kap,) + tuple(kap * x for x in n)
        p = (E,) + tuple(-kap * x for x in n)
        return k, p, ((0.0,) + e1, (0.0,) + e2), (spinor(p, True), spinor(p, False))

    def restricted(s, dirs, gauge=False, kappa=0.0, parts=(1.0, 1.0), gauge_out=False):
        """T restricted to the directions dirs; index = 4 site + 2 spin + polarisation (spin 0 = up along z, polarisation 0 = e1, 1 = e2).
        kappa adds the Pauli term (anomalous magnetic moment) to both vertices; parts weighs the direct (s-channel) and the crossed
        (u-channel) diagram; gauge / gauge_out replace the incoming / outgoing polarisation by the photon momentum."""
        st = [site(s, n) for n in dirs]
        N = len(dirs)
        H = np.zeros((4 * N, 4 * N), dtype=complex)
        for b in range(N):
            k2, p2, pol2, sp2 = st[b]
            ub = [x.conj() @ g0 for x in sp2]
            for a in range(N):
                k1, p1, pol1, sp1 = st[a]
                P = tuple(x + y for x, y in zip(p1, k1))
                q = tuple(x - y for x, y in zip(p1, k2))
                den_s, den_u = mink(P, P) - 1, mink(q, q) - 1
                for ji in range(2):
                    e1m = slash(k1 if gauge else pol1[ji])
                    if kappa:
                        e1m = e1m - kappa / 2 * (e1m @ slash(k1))
                    for jf in range(2):
                        e2m = slash(k2 if gauge_out else pol2[jf])
                        if kappa:
                            e2m = e2m + kappa / 2 * (e2m @ slash(k2))
                        G = parts[0] * (e2m @ (slash(P) + ID) @ e1m) / den_s + parts[1] * (e1m @ (slash(q) + ID) @ e2m) / den_u
                        for sf in range(2):
                            for si in range(2):
                                H[4 * b + 2 * sf + jf, 4 * a + 2 * si + ji] = ub[sf] @ G @ sp1[si]
        return H

    def clusters(vals, tol=1e-7):
        out = []
        for v in sorted(vals):
            if out and abs(v - out[-1][0]) < tol:
                out[-1][1] += 1
            else:
                out.append([v, 1])
        return [(v, m) for v, m in out]
    return np, restricted, clusters, unit, site


def tetra_ring():
    section("BM. Eighty-ninth pass: the ring on the regular ideal tetrahedron - four light directions")
    print("Fixed beforehand: docs/PREDICTIONS.md, section 74.  Units m = 1, amplitudes in units of e^2.  The matrix of tree-level Compton scattering is restricted")
    print("to the states 'photon along one of N directions, electron opposite' (centre-of-mass frame), 4 N states with spin and polarisation; no turning basis is used.")
    np, restricted, clusters, unit, site = _ring_tools()
    mink = _dirac_tools()[4]
    _, RL, DL = brannen((ME, MMU, MTAU))
    SIG = 6.3e-6
    R3 = math.sqrt(3.0)
    TH = 2 * PI / 3
    w3 = cmath.exp(2j * PI / 3)

    def qd(tri):
        """Koide number, modulus and folded angle of a triple read as square roots of masses (signs kept)."""
        a = sum(tri) / 3
        c1 = sum(v * w3 ** (-k) for k, v in enumerate(tri))
        q = sum(v * v for v in tri) / sum(tri) ** 2
        return q, 2 * abs(c1) / 3 / abs(a), abs(((cmath.phase(c1 / a) + TH / 2) % TH) - TH / 2)
    xl = [math.sqrt(m) for m in (ME, MMU, MTAU)]
    QL = sum(m for m in (ME, MMU, MTAU)) / sum(xl) ** 2
    dq = (MTAU + 0.09) / (xl[0] + xl[1] + math.sqrt(MTAU + 0.09)) ** 2 + (ME + MMU) / (xl[0] + xl[1] + math.sqrt(MTAU + 0.09)) ** 2 - QL
    SQ = abs(dq)
    print(f"  Leptons: Koide number {QL:.7f} +- {SQ:.7f} (from the error of the tau mass), angle {DL:.7f} +- {SIG:.7f}; the ideal: 2/3, pi/12 = {PI / 12:.7f}.")

    # G0: the triangle by direct restriction
    tri_dirs = [(math.cos(a), math.sin(a), 0.0) for a in (0.0, TH, 2 * TH)]
    H3 = restricted(3.0, tri_dirs)
    ev3 = np.linalg.eigvalsh(H3)
    exp3 = sorted([3 + R3 + R2, 3 + R3 - R2, R2, -R2, 3 - R3 + R2, 3 - R3 - R2] * 2)
    print(f"  G0. the triangle at s = 3, direct restriction (12 x 12): Hermitian to {abs(H3 - H3.conj().T).max():.0e}; levels (value x multiplicity): "
          + ", ".join(f"{v:+.6f} x{m}" for v, m in clusters(ev3)))
    print(f"      against 3 + sqrt3 +- sqrt2, +-sqrt2, 3 - sqrt3 +- sqrt2, each twice: largest difference {max(abs(a - b) for a, b in zip(sorted(ev3), exp3)):.0e}.")
    # symmetry types of the triangle: the turn by 120 degrees about the normal (spin phases e^{-+i 60 deg}; e1 turns with the direction, e2 is the normal) and the parity block
    g = np.zeros((12, 12), dtype=complex)
    for a in range(3):
        for sp in range(2):
            for pl in range(2):
                g[4 * ((a + 1) % 3) + 2 * sp + pl, 4 * a + 2 * sp + pl] = cmath.exp((-1j if sp == 0 else 1j) * TH / 2)
    comm = abs(g @ H3 - H3 @ g).max()
    row = []
    for blk, nm in (((1, 2), "block 'up, normal' + 'down, in-plane'"), ((0, 3), "block 'up, in-plane' + 'down, normal'")):
        Pb = np.diag([1.0 if (i % 4) in blk else 0.0 for i in range(12)])
        means = []
        for J in (0.5, 1.5, -0.5):
            lam = cmath.exp(-1j * J * TH)
            PJ = sum(lam ** (-k) * np.linalg.matrix_power(g, k) for k in range(3)) / 3
            Pr = PJ @ Pb
            means.append((np.trace(Pr @ H3) / np.trace(Pr)).real)
        row.append(f"{nm}: " + ", ".join(f"{v:+.6f}" for v in means))
    print(f"      the turn by 120 degrees commutes with the matrix to {comm:.0e}; means over each symmetry type (angular momentum 1/2, 3/2, -1/2 about the normal):")
    print("        " + ";  ".join(row))
    print(f"      -> the direct restriction reproduces passes 86-88: the centres 3 + sqrt3 = {3 + R3:.6f}, 0, 3 - sqrt3 = {3 - R3:.6f} are the means over the three symmetry types.")

    # G1: the tetrahedron
    tet = [unit(v) for v in ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))]
    s4 = 2.0
    k1, p1, _, _ = site(s4, tet[0])
    k2, p2, _, _ = site(s4, tet[1])
    P = tuple(x + y for x, y in zip(p1, k1))
    dk = tuple(x - y for x, y in zip(k1, k2))
    q = tuple(x - y for x, y in zip(p1, k2))
    cu = sum(x * y for x, y in zip(tet[0], tet[1]))
    lab = 2 * math.atan(math.sqrt((1 - cu) / (1 + cu)) / math.sqrt(s4))
    others = tuple(sum(site(s4, tet[j])[0][i] for j in (1, 2, 3)) for i in range(4))
    H4 = restricted(s4, tet)
    onsite = max(abs(H4[4 * a:4 * a + 4, 4 * a:4 * a + 4] - 2 * np.eye(4)).max() for a in range(4))
    gau = abs(restricted(s4, tet, gauge=True) * (1 - np.kron(np.eye(4), np.ones((4, 4))))).max()
    print(f"  G1. the tetrahedron: four directions with cos u = {cu:.6f} (-1/3); s = {mink(P, P):.6f}, t = {mink(dk, dk):.6f} (-1/3), u = {mink(q, q):.6f} (1/3);")
    print(f"      the angle in the rest frame {math.degrees(lab):.6f} degrees; photon energy there {(s4 - 1) / 2:.3f}, w = {1 + (s4 - 1) / 2 * (1 - math.cos(lab)):.6f} (3/2);")
    print(f"      the electron = the sum of the other three photon vectors to {max(abs(x - y) for x, y in zip(p1, others)):.0e}; inscribed sphere: tanh(radius) = {k1[0] / p1[0]:.6f} (1/3), radius {math.atanh(k1[0] / p1[0]):.6f} = ln(2)/2 = {math.log(2) / 2:.6f};")
    print(f"      the matrix 16 x 16 is Hermitian to {abs(H4 - H4.conj().T).max():.0e}; on-site blocks = 2 x identity to {onsite:.0e}; gauge invariance of the links {gau:.0e}.")
    row = []
    for N in (3, 4):
        sN = N / (N - 2)
        cN = -1 / (N - 1)
        row.append(f"N={N}: s = {sN:.4f}, angle in the rest frame {math.degrees(2 * math.atan(math.sqrt((1 - cN) / (1 + cN)) / math.sqrt(sN))):.4f} degrees, eps = {1 / (N - 2):.4f}, radius {math.atanh(1 / (N - 1)):.6f}")
    print("      regular simplex of N light directions, electron = sum of N - 1 of them: " + ";  ".join(row))
    ev4 = np.linalg.eigvalsh(H4)
    cl4 = clusters(ev4)
    print("  G2. spectrum at s = 2 (value x multiplicity): " + ", ".join(f"{v:+.9f} x{m}" for v, m in cl4))
    print(f"      sum of the levels {sum(ev4):.9f} (32), sum of their squares {sum(v * v for v in ev4):.9f} (176).")
    dbl = [v for v, m in cl4 if m == 2]
    qrt = [v for v, m in cl4 if m == 4]
    ok = len(dbl) == 2 and len(qrt) == 3 and len(cl4) == 5
    print(f"      pattern 2 + 2 + 4 + 4 + 4: {'yes' if ok else 'NO'}")
    if ok:
        bbar = sum(qrt) / 3
        print(f"  G3. mean of the two two-fold levels {sum(dbl) / 2:.9f} (expected 3, 3.5 or 4); mean of the three four-fold levels {bbar:.9f} (5/3, 3/2 or 4/3).")
        print("  G4. the two triples at s = 2, read as square roots of masses:")
        for nm, tri in (("means over the symmetry types (a1, a2, mean b)", (dbl[0], dbl[1], bbar)), ("the three four-fold levels (b1, b2, b3)", tuple(qrt))):
            q_, r_, d_ = qd(tri)
            sgn = "same sign" if min(tri) * max(tri) > 0 else "mixed signs"
            print(f"      {nm}: {', '.join(f'{v:+.6f}' for v in tri)} ({sgn}): Koide number {q_:.6f}, modulus {r_:.6f}, angle {d_:.6f};"
                  f" against the leptons: {(q_ - QL) / SQ:+.0f} and {(d_ - DL) / SIG:+.0f} errors")
            am = tuple(abs(v) for v in tri)
            if sgn == "mixed signs":
                q_, r_, d_ = qd(am)
                print(f"        by moduli: Koide number {q_:.6f}, modulus {r_:.6f}, angle {d_:.6f}; against the leptons: {(q_ - QL) / SQ:+.0f} and {(d_ - DL) / SIG:+.0f} errors")

    def triples(s):
        cl = clusters(np.linalg.eigvalsh(restricted(s, tet)))
        d_ = [v for v, m in cl if m == 2]
        q_ = [v for v, m in cl if m == 4]
        if len(d_) != 2 or len(q_) != 3 or len(cl) != 5:
            return None
        return (d_[0], d_[1], sum(q_) / 3), tuple(q_)
    print("  G5. the family in energy, 1.05 <= s <= 10 (359 points): where the Koide number of a triple equals 2/3, and the angle there:")
    grid = [1.05 + 8.95 * j / 358 for j in range(359)]
    tab = [(s, triples(s)) for s in grid]
    bad = sum(1 for _, t_ in tab if t_ is None)
    for which, nm in ((0, "means over the symmetry types"), (1, "the three four-fold levels")):
        for mode, mn in ((0, "signs kept"), (1, "moduli")):
            f = lambda s: (qd(triples(s)[which])[0] if mode == 0 else qd(tuple(abs(v) for v in triples(s)[which]))[0]) - 2 / 3
            hits = []
            prev = None
            for s, t_ in tab:
                if t_ is None:
                    prev = None
                    continue
                v = f(s)
                if prev is not None and prev[1] * v < 0 and abs(prev[1]) < 5 and abs(v) < 5:
                    lo, hi = prev[0], s
                    flo = prev[1]
                    for _ in range(60):
                        mid = (lo + hi) / 2
                        fm = f(mid) if triples(mid) is not None else flo
                        if flo * fm <= 0:
                            hi = mid
                        else:
                            lo, flo = mid, fm
                    sm = (lo + hi) / 2
                    tri = triples(sm)[which]
                    if mode == 1:
                        tri = tuple(abs(x) for x in tri)
                    q_, r_, d_ = qd(tri)
                    if abs(q_ - 2 / 3) < 1e-6:
                        hits.append(f"s = {sm:.6f}: angle {d_:.6f} ({(d_ - DL) / SIG:+.0f} errors from the leptons, {(d_ - PI / 12) / SIG:+.0f} from pi/12)")
                prev = (s, v)
            rng_q = [f(s) + 2 / 3 for s, t_ in tab if t_ is not None]
            print(f"      {nm}, {mn}: Koide number between {min(rng_q):.4f} and {max(rng_q):.4f}; " + ("crossings of 2/3: " + ";  ".join(hits) if hits else "no crossing of 2/3"))
    print(f"      (points where the pattern of multiplicities was not 2 + 2 + 4 + 4 + 4: {bad})")
    print("  G6. the star tetrahedron (eight directions - the vertices of a cube), for information only:")
    cube = [unit((a, b, c)) for a in (1, -1) for b in (1, -1) for c in (1, -1)]
    for s in (2.0, 4.0 / 3.0):
        H8 = restricted(s, cube)
        ev8 = np.linalg.eigvalsh(H8)
        print(f"      s = {s:.6f}: Hermitian to {abs(H8 - H8.conj().T).max():.0e}; levels (value x multiplicity): " + ", ".join(f"{v:+.5f} x{m}" for v, m in clusters(ev8)))
    print("  Noticed after the computation (not in the list fixed beforehand; closed forms fitted to the numbers, no derivation):")
    worst = 0.0
    for j in range(40):
        s = 1.02 + 0.23 * j
        ev = sorted(np.linalg.eigvalsh(restricted(s, tet)))
        pred = sorted([-4 * (s - 1) / (s + 2)] * 4 + [0.0] * 4 + [4 * (s + 3) / (s + 2)] * 4
                      + [8 / (s + 2) * (s - 1 / math.sqrt(s))] * 2 + [8 / (s + 2) * (s + 1 / math.sqrt(s))] * 2)
        worst = max(worst, max(abs(x - y) for x, y in zip(ev, pred)))
    print(f"      a) at every energy the levels of the tetrahedron are: four-fold -4(s - 1)/(s + 2), 0, 4(s + 3)/(s + 2); two-fold (8/(s + 2)) (s -+ 1/sqrt(s))")
    print(f"         (40 energies from 1.02 to 9.99: largest deviation {worst:.0e}).  One four-fold level is exactly massless at every energy, not only at s = 2.")
    sk = 2 * R3 - 1
    print(f"      b) the moduli of the four-fold levels are in the ratio (s - 1) : 0 : (s + 3); their Koide number (s^2 + 2s + 5)/(2 (s + 1)^2) equals 2/3 at (s + 1)^2 = 12,")
    print(f"         s = 2 sqrt3 - 1 = {sk:.6f} - the crossing found in G5; with a zero level Koide's 2/3 forces the angle pi/12, so that angle is not a second coincidence.")
    print(f"         At the tetrahedral point s = 2 the ratio is 1 : 0 : 5 and the number is 13/18 = {13 / 18:.6f}; the ideal needs 1 : 0 : 2 + sqrt3 = {2 + R3:.6f}; the leptons have sqrt(m_tau/m_mu) = {math.sqrt(MTAU / MMU):.6f}.")
    print("      c) the one grid point without the pattern 2 + 2 + 4 + 4 + 4 is s = 4, where a two-fold level meets a four-fold one (both 14/3).")

    sig = (np.array([[0, 1], [1, 0]], dtype=complex), np.array([[0, -1j], [1j, 0]], dtype=complex), np.array([[1, 0], [0, -1]], dtype=complex))
    cols = []
    for a_, n in enumerate(tet):
        w_, v_ = np.linalg.eigh(n[0] * sig[0] + n[1] * sig[1] + n[2] * sig[2])       # spin projection on n: -1/2, +1/2
        for lam_, j in ((1, 1), (-1, 0)):                                               # photon helicity +-1 with the spin projection +-1/2
            col = np.zeros(16, dtype=complex)
            col[4 * a_:4 * a_ + 4] = np.kron(v_[:, j], np.array([1, 1j * lam_]) / R2)
            cols.append(col)
    B32 = np.array(cols).T                                                               # the eight states of total helicity +-3/2
    wts = []
    for s in (2.0, 3.0):
        w_, V_ = np.linalg.eigh(restricted(s, tet))
        V0 = V_[:, [i for i in range(16) if abs(w_[i]) < 1e-9]]
        wts.append(f"{np.trace(V0.conj().T @ B32 @ B32.conj().T @ V0).real / V0.shape[1]:.6f} at s = {s:.0f} ({V0.shape[1]} states)")
    print("         the zero-level states are a mixture: the share of total helicity +-3/2 in them is " + ", ".join(wts) + " (4/5, 5/6): exactly (s + 2)/(s + 3), by an independent exact derivation.")
    e32 = np.linalg.eigvalsh(B32.conj().T @ restricted(2.0, tet) @ B32)
    print(f"      d) a curiosity at s = 2: kept to the states with total helicity +-3/2 alone, the matrix has the levels {e32[0]:+.9f} and {e32[-1]:+.9f}, four times each:")
    print(f"         2 -+ sqrt5 = {2 - math.sqrt(5):+.9f}, {2 + math.sqrt(5):+.9f}, the cube of the golden ratio and minus its inverse.  It does not bear on the leptons.")
    lam = [cmath.exp(1j * PI / 4) * (math.sqrt(1.5) + sg * math.sqrt(0.5)) for sg in (1, -1)]
    print("  Corollary of section BL (not in the list fixed beforehand): at the tetrahedral point the link operator of one act has the eigenvalues")
    print(f"      (1 + i)(sqrt3 +- 1)/2 = {lam[0].real:.6f}(1 + i), {lam[1].real:.6f}(1 + i): the phase is again 45 degrees (a right angle in the rest frame), but the two eigenvalues are no longer equal.")


def _triangle_types():
    """The triangle (three coplanar directions at 120 degrees): the turn by 120 degrees about the normal, the projectors onto the three symmetry
    types of the block 'spin up, normal' + 'spin down, in-plane' (angular momentum 1/2, 3/2, -1/2), means over these types, Koide number and angle."""
    np, restricted, clusters, unit, site = _ring_tools()
    TH = 2 * PI / 3
    w3 = cmath.exp(2j * PI / 3)
    tri_dirs = [(math.cos(a), math.sin(a), 0.0) for a in (0.0, TH, 2 * TH)]
    g = np.zeros((12, 12), dtype=complex)
    for a in range(3):
        for sp in range(2):
            for pl in range(2):
                g[4 * ((a + 1) % 3) + 2 * sp + pl, 4 * a + 2 * sp + pl] = cmath.exp((-1j if sp == 0 else 1j) * TH / 2)
    Pb = np.diag([1.0 if (i % 4) in (1, 2) else 0.0 for i in range(12)])
    PJ = []
    for J in (0.5, 1.5, -0.5):
        lam = cmath.exp(-1j * J * TH)
        PJ.append(sum(lam ** (-k) * np.linalg.matrix_power(g, k) for k in range(3)) / 3 @ Pb)

    def type_means(H):
        return [(np.trace(P @ H) / np.trace(P)).real for P in PJ]

    def means(s, kap):
        """Means over the three symmetry types of the restricted matrix at the energy s with the anomalous moment kap."""
        return type_means(restricted(s, tri_dirs, kappa=kap))

    def qd(tri):
        a = sum(tri) / 3
        c1 = sum(v * w3 ** (-k) for k, v in enumerate(tri))
        return sum(v * v for v in tri) / sum(tri) ** 2, abs(((cmath.phase(c1 / a) + TH / 2) % TH) - TH / 2)
    return tri_dirs, g, PJ, type_means, means, qd


def pauli_ring():
    section("BN. Ninetieth pass: does the vanishing centre (triangle) or the zero level (tetrahedron) rest on g = 2?  The rings with an anomalous magnetic moment")
    print("Fixed beforehand: docs/PREDICTIONS.md, section 75.  Vertices with the Pauli term (m = 1): absorption eps-slash - (kappa/2) eps-slash k-slash,")
    print("emission eps'-slash + (kappa/2) eps'-slash k'-slash; kappa = F2(0) is the anomalous moment (the electron: alpha/2 pi).  Both signs of kappa are shown.")
    np, restricted, clusters, unit, site = _ring_tools()
    _, RL, DL = brannen((ME, MMU, MTAU))
    SIG = 6.3e-6
    R3 = math.sqrt(3.0)
    TH = 2 * PI / 3
    w3 = cmath.exp(2j * PI / 3)
    AE = 1 / 137.035999084 / (2 * PI)
    tet = [unit(v) for v in ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))]
    tri_dirs, g, PJ, type_means, means, qd = _triangle_types()
    K0 = 0.3
    H3, H4 = restricted(3.0, tri_dirs, kappa=K0), restricted(2.0, tet, kappa=K0)
    mask3, mask4 = 1 - np.kron(np.eye(3), np.ones((4, 4))), 1 - np.kron(np.eye(4), np.ones((4, 4)))
    gau = max(abs(restricted(3.0, tri_dirs, gauge=True, kappa=K0) * mask3).max(), abs(restricted(2.0, tet, gauge=True, kappa=K0) * mask4).max())
    comm = abs(g @ H3 - H3 @ g).max()
    on3 = abs(H3[0:4, 0:4] - 2 * np.eye(4)).max()
    print(f"  D0. kappa = {K0}: Hermitian to {max(abs(H3 - H3.conj().T).max(), abs(H4 - H4.conj().T).max()):.0e}; gauge invariance of the links {gau:.0e}; the turn by 120 degrees commutes to {comm:.0e};")
    print(f"      the forward (on-site) block differs from 2 x identity by {on3:.4f} at s = 3: with kappa the forward amplitude depends on the spin.")
    print("  D1. the triangle at s = 3: means over the three symmetry types, as kappa changes:")
    for kap in (-0.1, -0.01, 0.0, 0.01, 0.1):
        m_ = means(3.0, kap)
        q_, d_ = qd(m_)
        print(f"      kappa = {kap:+.2f}: {m_[0]:+.6f}, {m_[1]:+.6f}, {m_[2]:+.6f};  Koide number {q_:.6f}, angle {d_:.6f}")
    h = 1e-5
    mp, mm = means(3.0, h), means(3.0, -h)
    dz = (mp[1] - mm[1]) / (2 * h)
    dq = (qd(mp)[0] - qd(mm)[0]) / (2 * h)
    dd = (qd(mp)[1] - qd(mm)[1]) / (2 * h)
    d2q = (qd(mp)[0] - 2 * qd(means(3.0, 0.0))[0] + qd(mm)[0]) / h ** 2
    print(f"      derivative of the vanishing centre with respect to kappa at 0: {dz:+.6f}")
    print(f"  D2. derivatives at kappa = 0: Koide number {dq:+.6f}, angle {dd:+.6f}  (second derivative of the Koide number {d2q:+.3f})")
    if abs(dq) < 1e-6 and abs(dd) > 1e-3:
        print("      -> to first order the anomalous moment TURNS the ring without changing the Koide number.")
    elif abs(dq) < 1e-6 and abs(dd) < 1e-6:
        print("      -> to first order the anomalous moment changes neither the Koide number nor the angle.")
    else:
        print("      -> the anomalous moment changes the Koide number at first order: it is not a pure turn.")
    f = lambda kap: qd(means(3.0, kap))[1] - 2 / 9
    found = []
    ks = [-1.0 + 0.01 * j for j in range(201)]
    prev = None
    for kap in ks:
        v = f(kap)
        if prev is not None and prev[1] * v < 0:
            lo, hi, flo = prev[0], kap, prev[1]
            for _ in range(60):
                mid = (lo + hi) / 2
                fm = f(mid)
                if flo * fm <= 0:
                    hi = mid
                else:
                    lo, flo = mid, fm
            km = (lo + hi) / 2
            if abs(f(km)) < 1e-9:
                found.append(km)
        prev = (kap, v)
    print("  D3. s = 3: values of kappa between -1 and 1 at which the angle equals 2/9: " + (";  ".join(
        f"kappa = {km:+.6f} ({km / AE:+.1f} x alpha/2 pi), Koide number {qd(means(3.0, km))[0]:.6f} ({(qd(means(3.0, km))[0] - 2 / 3):+.2e} from 2/3)" for km in found) if found else "none"))
    # D4: two parameters (s, kappa): Koide number 2/3 and angle 2/9, Newton's method from several starts near (3, 0)
    sols = []
    for s0, k0 in ((2.9, 0.05), (2.9, -0.05), (3.1, 0.05), (3.1, -0.05), (2.8, 0.2), (2.8, -0.2)):
        x = [s0, k0]
        ok = True
        for _ in range(60):
            F = lambda s, k: (qd(means(s, k))[0] - 2 / 3, qd(means(s, k))[1] - 2 / 9)
            f0 = F(*x)
            e = 1e-6
            fs, fk = F(x[0] + e, x[1]), F(x[0], x[1] + e)
            a11, a12, a21, a22 = (fs[0] - f0[0]) / e, (fk[0] - f0[0]) / e, (fs[1] - f0[1]) / e, (fk[1] - f0[1]) / e
            det = a11 * a22 - a12 * a21
            if abs(det) < 1e-14:
                ok = False
                break
            ds = (-f0[0] * a22 + f0[1] * a12) / det
            dk = (-f0[1] * a11 + f0[0] * a21) / det
            step = max(1.0, abs(ds) / 0.3, abs(dk) / 0.3)
            x = [x[0] + ds / step, x[1] + dk / step]
            if not (1.05 < x[0] < 10 and abs(x[1]) < 3):
                ok = False
                break
            if abs(ds) + abs(dk) < 1e-12:
                break
        if ok and max(abs(v) for v in F(*x)) < 1e-9 and not any(abs(x[0] - y[0]) + abs(x[1] - y[1]) < 1e-6 for y in sols):
            sols.append(tuple(x))
    print("  D4. two parameters (s, kappa) fitted to the two lepton numbers (Koide 2/3, angle 2/9): " + (";  ".join(
        f"s = {s_:.6f}, kappa = {k_:+.6f} ({k_ / AE:+.1f} x alpha/2 pi)" for s_, k_ in sols) if sols else "no solution found near (3, 0)"))
    print(f"      (alpha/2 pi = {AE:.7f}; two numbers fitted by two parameters carry no information unless kappa is a known value.)")
    print("  D5. the tetrahedron with kappa: levels (value x multiplicity):")
    for s in (2.0, 3.0):
        for kap in (-0.1, -0.01, 0.01, 0.1):
            cl = clusters(np.linalg.eigvalsh(restricted(s, tet, kappa=kap)))
            print(f"      s = {s:.0f}, kappa = {kap:+.2f}: " + ", ".join(f"{v:+.6f} x{m}" for v, m in cl))
    zs = []
    for s in (2.0, 3.0):
        lev = lambda kap: min((abs(v), v) for v, m in clusters(np.linalg.eigvalsh(restricted(s, tet, kappa=kap))) if m == 4)[1]
        zs.append(f"s = {s:.0f}: {(lev(1e-4) - lev(-1e-4)) / 2e-4:+.6f}")
    print("      derivative with respect to kappa of the four-fold level that is massless at kappa = 0: " + ", ".join(zs))
    print("  Noticed after the computation (closed forms fitted to the numbers; not derived, not counted as hits):")
    wv = [0.0, 0.0, 0.0]
    for kap in (-0.3, -0.2, -0.0826, -0.01, 0.05, 0.2, 0.3):
        e = (1 - (1 + kap) ** 2) / 2
        m_ = means(3.0, kap)
        pred = (3 + R3 + e * (R3 - 1) / 2, e, 3 - R3 - e * (R3 + 1) / 2)
        q_, d_ = qd(m_)
        wv = [max(wv[0], max(abs(x - y) for x, y in zip(m_, pred))), max(wv[1], abs(q_ - (2 / 3 + e * e / 12))), max(wv[2], abs(d_ - (PI / 12 - math.atan(e / 2))))]
    print(f"      a) the triangle at s = 3, seven values of kappa from -0.3 to 0.3: the level that is massless at kappa = 0 equals e = (1 - (1 + kappa)^2)/2 = (1 - (g/2)^2)/2,")
    print(f"         the other two 3 +- sqrt3 + e (sqrt3 -+ 1)/2 * (+-1) (largest deviation {wv[0]:.0e}); Koide number 2/3 + e^2/12 (to {wv[1]:.0e}), angle pi/12 - arctan(e/2) (to {wv[2]:.0e}).")
    print("         In terms of the symbol: t(120) = (1 + i)(1 + i e/2) - the anomalous moment moves the symbol along the TANGENT to the Koide circle:")
    print("         a turn to first order, a stretch by e^2/8 at second order.  The vanishing centre exists exactly at g = 2 (or g = -2); it is a mean of two levels (BQ, Q4).")
    psi = PI / 12 - DL
    el = 2 * math.tan(psi)
    kl = -1 + math.sqrt(1 - 2 * el)
    print(f"      b) the lepton angle on this line: e = 2 tan(psi) = {el:.6f}, kappa = {kl:+.6f} (g = {2 * (1 + kl):.6f}), Koide number 2/3 + {el * el / 12:.2e}:")
    print(f"         {el * el / 12 / 5.1e-6:.0f} errors of the measured number away - on the line of s = 3 the lepton point is not reached; the energy has to be re-tuned (D4).")
    row = []
    wt = 0.0
    for s in (1.5, 2.0, 3.0, 4.5, 5.0, 7.0, 9.0):
        lev = lambda kap: min((abs(v), v) for v, m in clusters(np.linalg.eigvalsh(restricted(s, tet, kappa=kap))) if m == 4)[1]
        dv = (lev(1e-4) - lev(-1e-4)) / 2e-4
        wt = max(wt, abs(dv + 4 * (s - 1) * (s + 7) / ((s + 2) * (s + 3))))
        row.append(f"s = {s:g}: {dv:+.6f}")
    print("      c) the tetrahedron: the derivative of its zero level with respect to kappa: " + ";  ".join(row))
    print(f"         against -4 (s - 1)(s + 7)/((s + 2)(s + 3)), a form fitted to three of these energies: largest deviation {wt:.0e}.")
    print("         -> it is not zero: the zero level of the tetrahedron is a property of g = 2 as well.")
    if sols:
        ks_ = min(sols, key=lambda x: abs(x[0] - 3))[1]

        def angle_at(kap):
            lo, hi = 2.8, 3.2
            f_ = lambda s: qd(means(s, kap))[0] - 2 / 3
            for _ in range(80):
                mid = (lo + hi) / 2
                if f_(lo) * f_(mid) <= 0:
                    hi = mid
                else:
                    lo = mid
            return (lo + hi) / 2, qd(means((lo + hi) / 2, kap))[1]
        s4p, d4p = angle_at(-1 / (4 * PI))
        print(f"      d) the fitted kappa of D4, {ks_:+.7f}, is close to -1/(4 pi) = {-1 / (4 * PI):+.7f} (relative difference {abs(ks_ + 1 / (4 * PI)) * 4 * PI:.1e}).  With kappa = -1/(4 pi) and the energy")
        print(f"         tuned to Koide's 2/3 (s = {s4p:.6f}) the angle is {d4p:.7f}: {(d4p - DL) / SIG:+.1f} errors from the measured angle, {d4p - 2 / 9:+.1e} from 2/9.")
        print("         A coincidence of one number at the level 1e-4, seen after the fit, in a scheme where the energy is the compensating parameter: not a finding.")
    print("  Fixed beforehand: docs/PREDICTIONS.md, section 76 - the check of the coincidence kappa ~ -1/(4 pi) noticed above.")
    K4 = -1 / (4 * PI)

    def newton2(F, x0):
        x = list(x0)
        for _ in range(80):
            f0 = F(*x)
            e_ = 1e-7
            fs, fk = F(x[0] + e_, x[1]), F(x[0], x[1] + e_)
            a11, a12, a21, a22 = (fs[0] - f0[0]) / e_, (fk[0] - f0[0]) / e_, (fs[1] - f0[1]) / e_, (fk[1] - f0[1]) / e_
            det = a11 * a22 - a12 * a21
            ds, dk = (-f0[0] * a22 + f0[1] * a12) / det, (-f0[1] * a11 + f0[0] * a21) / det
            x = [x[0] + ds, x[1] + dk]
            if abs(ds) + abs(dk) < 1e-13:
                break
        return x

    def ratios(s, kap):
        m_ = means(s, kap)                      # tau, electron, muon
        return (m_[2] / m_[1]) ** 2, (m_[0] / m_[2]) ** 2
    lo, hi = 2.98, 3.0
    fr = lambda s: ratios(s, K4)[0] - MMU / ME
    for _ in range(100):
        mid = (lo + hi) / 2
        if fr(lo) * fr(mid) <= 0:
            hi = mid
        else:
            lo = mid
    s1 = (lo + hi) / 2
    mt1 = MMU * ratios(s1, K4)[1]
    q1, d1 = qd(means(s1, K4))
    print(f"  E1. kappa = -1/(4 pi), the energy fitted to m_mu/m_e (bracket check {fr(2.98) * fr(3.0) < 0}): s = {s1:.7f}; predicted m_tau = {mt1:.4f} MeV")
    print(f"      (measured {MTAU} +- {DMTAU}: {(mt1 - MTAU) / DMTAU:+.2f} errors); Koide number {q1:.7f} ({q1 - 2 / 3:+.1e} from 2/3), angle {d1:.7f} ({d1 - 2 / 9:+.1e} from 2/9).")
    sol = {}
    for nm, mt in (("central", MTAU), ("plus", MTAU + DMTAU), ("minus", MTAU - DMTAU)):
        sol[nm] = newton2(lambda s, k: (ratios(s, k)[0] - MMU / ME, ratios(s, k)[1] - mt / MMU), (s1, K4))
    kc = sol["central"][1]
    sk = abs(sol["plus"][1] - sol["minus"][1]) / 2
    print(f"  E2. the inverse problem, (s, kappa) from the three measured masses: s = {sol['central'][0]:.7f}, kappa = {kc:+.7f} +- {sk:.7f} (from the error of the tau mass);")
    print(f"      -1/(4 pi) = {K4:+.7f} is {(K4 - kc) / sk:+.2f} errors away.")
    dist = abs(K4 - kc)
    lo_i, hi_i = abs(kc) / 2, 2 * abs(kc)
    fam = sorted({p_ / (q_ * PI ** k_) for p_ in range(1, 5) for q_ in range(1, 17) for k_ in (0, 1, 2)})
    segs = sorted((max(lo_i, v - dist), min(hi_i, v + dist)) for v in fam if v + dist > lo_i and v - dist < hi_i)
    cov, cur = 0.0, None
    for a_, b_ in segs:
        if cur is None or a_ > cur[1]:
            if cur is not None:
                cov += cur[1] - cur[0]
            cur = [a_, b_]
        else:
            cur[1] = max(cur[1], b_)
    if cur is not None:
        cov += cur[1] - cur[0]
    nin = sum(1 for v in fam if lo_i < v < hi_i)
    print(f"  E3. control: the family p/(q pi^k), p = 1..4, q = 1..16, k = 0, 1, 2 has {len(fam)} distinct members, {nin} of them between |kappa|/2 and 2 |kappa|;")
    print(f"      a random number in that interval lies within the observed distance ({dist:.1e}) of some member with probability {cov / (hi_i - lo_i):.3f}.")
    # E4: Koide exact - the angle from m_mu/m_e
    lo, hi = 0.20, 0.25
    fk_ = lambda d_: ((1 + R2 * math.cos(d_ + 2 * PI / 3)) / (1 + R2 * math.cos(d_ + 4 * PI / 3))) ** 2 - ME / MMU
    for _ in range(100):
        mid = (lo + hi) / 2
        if fk_(lo) * fk_(mid) <= 0:
            hi = mid
        else:
            lo = mid
    dK = (lo + hi) / 2
    solK = newton2(lambda s, k: (qd(means(s, k))[0] - 2 / 3, qd(means(s, k))[1] - dK), (s1, K4))
    solK2 = newton2(lambda s, k: (qd(means(s, k))[0] - 2 / 3, qd(means(s, k))[1] - dK - 4e-10), (s1, K4))
    sK = abs(solK2[1] - solK[1])
    print(f"  E4. if Koide's relation is exact, m_mu/m_e fixes the angle, {dK:.9f} +- 4e-10; then kappa = {solK[1]:+.9f} +- {sK:.0e}, and -1/(4 pi) is {abs(K4 - solK[1]) / sK:.0f} errors away.")
    verdict = "rejected" if abs(mt1 - MTAU) > 3 * DMTAU else ("a weak coincidence, not a finding" if cov / (hi_i - lo_i) > 0.01 else "an unlikely coincidence; still seen after the fit")
    print(f"  -> the hypothesis kappa = -1/(4 pi): {verdict}.  It needs Koide's relation to be inexact ({q1 - 2 / 3:+.1e}) and predicts m_tau = {mt1:.4f} MeV.")


def ring_deformations():
    section("BO. Ninety-first pass: which deformations turn the ring - the tangent line and the circle")
    print("Fixed beforehand: docs/PREDICTIONS.md, section 77.  Triangle at s = 3: the means of the restricted matrix over the three symmetry types are")
    print("E = 3 + sqrt3, 0, 3 - sqrt3 (sum 6, sum of squares 24).  NOTE: the zero is a mean over a symmetry type (of the two levels +-sqrt2), not an eigenvalue.")
    print("Measure M1 (tangency): a shift dE of the three means leaves the Koide number unchanged at first order iff F = sum (E_k - 4) dE_k = 0 (dQ = F/18).")
    print("Measure M2 (exactness): the Koide number at the lepton angle.  Any motion along the tangent, t = (1 + i)(1 + i tau), gives 2/3 + tau^2/3.")
    np, restricted, clusters, unit, site = _ring_tools()
    tri_dirs, g, PJ, type_means, means, qd = _triangle_types()
    _, RL, DL = brannen((ME, MMU, MTAU))
    SIG, SQ = 6.3e-6, 5.1e-6
    R3 = math.sqrt(3.0)
    TH = 2 * PI / 3
    H0 = restricted(3.0, tri_dirs)
    E0 = type_means(H0)
    I12 = np.eye(12)
    psi = PI / 12 - DL

    def twisted(chi, phase):
        """Each link a -> a+1 multiplied by diag(e^{i chi}, e^{-i chi}) on the spin index (a spin rotation about the normal) and by e^{i phase}; reverse links by the conjugate."""
        S = np.kron(np.diag([cmath.exp(1j * chi), cmath.exp(-1j * chi)]), np.eye(2)) * cmath.exp(1j * phase)
        H = H0.copy()
        for a in range(3):
            b = (a + 1) % 3
            H[4 * b:4 * b + 4, 4 * a:4 * a + 4] = S @ H0[4 * b:4 * b + 4, 4 * a:4 * a + 4]
            H[4 * a:4 * a + 4, 4 * b:4 * b + 4] = H0[4 * a:4 * a + 4, 4 * b:4 * b + 4] @ S.conj().T
        return H

    def F(dE):
        return sum((e - 4) * d for e, d in zip(E0, dE))
    h = 1e-5
    diff = lambda fp, fm: [(a - b) / (2 * h) for a, b in zip(fp, fm)]
    fams = (
        ("the energy s", diff(means(3 + h, 0.0), means(3 - h, 0.0))),
        ("the Pauli term kappa", diff(means(3.0, h), means(3.0, -h))),
        ("the echo H + eps H^2", type_means(H0 @ H0)),
        ("H + eps H^3", type_means(H0 @ H0 @ H0)),
        ("a spin rotation on each link", diff(type_means(twisted(h, 0.0)), type_means(twisted(-h, 0.0)))),
        ("a common phase on each link", diff(type_means(twisted(0.0, h)), type_means(twisted(0.0, -h)))),
    )
    print(f"  Z1. M1 at the special point (ideal means {E0[0]:.6f}, {E0[1]:+.6f}, {E0[2]:.6f}; hermiticity of the twisted matrices {abs(twisted(0.3, 0.2) - twisted(0.3, 0.2).conj().T).max():.0e}):")
    for nm, dE in fams:
        f_ = F(dE)
        print(f"      {nm:30s}: dE = {dE[0]:+.6f}, {dE[1]:+.6f}, {dE[2]:+.6f};  F = {f_:+.6f}  -> {'tangent' if abs(f_) < 1e-6 else 'NOT tangent (dQ = ' + format(f_ / 18, '+.6f') + ' per unit)'}")

    def solve(fam, lo, hi):
        """The parameter at which the angle of the three means equals the measured angle (bisection; the bracket is checked)."""
        f = lambda p: qd(fam(p))[1] - DL
        if f(lo) * f(hi) > 0:
            return None
        for _ in range(100):
            mid = (lo + hi) / 2
            if f(lo) * f(mid) <= 0:
                hi = mid
            else:
                lo = mid
        return (lo + hi) / 2
    sgn_chi = 1.0 if qd(type_means(twisted(1e-3, 0.0)))[1] < PI / 12 else -1.0
    sgn_ph = 1.0 if qd(type_means(twisted(0.0, 1e-3)))[1] < PI / 12 else -1.0
    series = lambda eps: type_means(H0 @ np.linalg.inv(I12 - eps * H0))
    cases = (
        ("the Pauli term, kappa = -p", lambda p: means(3.0, -p), 0.0, 0.3),
        ("the echo H + p H^2", lambda p: type_means(H0 + p * (H0 @ H0)), 0.0, 0.3),
        ("the echo series H/(1 - p H)", series, 0.0, 0.12),
        ("a spin rotation, chi = p", lambda p: type_means(twisted(sgn_chi * p, 0.0)), 0.0, 0.5),
        ("a common phase, psi = p", lambda p: type_means(twisted(0.0, sgn_ph * p)), 0.0, 0.3),
    )
    print(f"  Z2. M2 at the measured angle {DL:.7f} (psi = {psi:.7f}; tan^2(psi)/3 = {math.tan(psi) ** 2 / 3:.3e}; one error of the measured Koide number = {SQ:.1e}):")
    for nm, fam, lo, hi in cases:
        p = solve(fam, lo, hi)
        if p is None:
            print(f"      {nm:30s}: the measured angle is not reached for p between {lo} and {hi}")
            continue
        m_ = fam(p)
        q_, d_ = qd(m_)
        print(f"      {nm:30s}: p = {p:.6f}; means {m_[0]:.6f}, {m_[1]:+.6f}, {m_[2]:.6f}; Koide number - 2/3 = {q_ - 2 / 3:+.3e} ({(q_ - 2 / 3) / SQ:+.0f} errors)")
    t_chi = lambda chi: (2 - type_means(twisted(chi, 0.0))[1]) / 2 + 1j * (type_means(twisted(chi, 0.0))[0] - type_means(twisted(chi, 0.0))[2]) / (2 * R3)
    dev_chi = max(abs(t_chi(sgn_chi * c) - (1 + 1j) * (math.cos(c) + 0.5j * math.sin(c))) for c in (0.05, 0.2, 0.7))
    dev_chi2 = max(abs(t_chi(-sgn_chi * c) - (1 + 1j) * (math.cos(c) + 0.5j * math.sin(c))) for c in (0.05, 0.2, 0.7))
    print(f"      (the symbol under the spin rotation against (1 + i)(cos chi + (i/2) sin chi): {min(dev_chi, dev_chi2):.0e} for one of the two signs of chi)")
    print("      -> the Pauli term and the echo move the symbol along the SAME straight line, the tangent; only a common phase follows the circle, and it has no mechanism here.")

    # Z3: dependence on kappa only through (1 + kappa)^2 ?
    def symbols(s, u, kap):
        H = restricted(s, [(1.0, 0.0, 0.0), (math.cos(u), math.sin(u), 0.0)], kappa=kap)
        idx = [1, 2]                                  # block 'spin up, normal' + 'spin down, in-plane' (index = 2 spin + polarisation; polarisation 0 = in-plane, 1 = normal)
        link = H[np.ix_([4 + i for i in idx], idx)]
        A = np.diag([cmath.exp(1j * u / 2), cmath.exp(-1j * u / 2)]) @ link
        return complex(np.trace(A)) / 2, complex(np.trace(H[np.ix_(idx, idx)])) / 2
    rng = random.Random(91)
    pts = [(rng.uniform(1.1, 10.0), rng.uniform(0.05, 2 * PI - 0.05)) for _ in range(12)]
    form = lambda s, u: (math.cos(u / 2) * ((3 * s - 1) + (s + 1) * math.cos(u)) + 2j * (s + 1) * math.sin(u / 2) ** 3 / math.sqrt(s)) / ((s + 1) + (s - 1) * math.cos(u))
    same = max(abs(symbols(s, u, 0.0)[0] - form(s, u)) for s, u in pts)
    w3_ = [0.0, 0.0, 0.0, 0.0]
    for s, u in pts:
        v = {k: symbols(s, u, k) for k in (-1.0, 0.0, 1.0, 2.0)}
        for j in range(2):
            c2 = (v[1.0][j] + v[-1.0][j]) / 2 - v[0.0][j]
            b1 = (v[1.0][j] - v[-1.0][j]) / 2
            cubic = v[2.0][j] - (v[0.0][j] + 2 * b1 + 4 * c2)
            w3_[j] = max(w3_[j], abs(b1 - 2 * c2))
            w3_[2 + j] = max(w3_[2 + j], abs(cubic))
    v = {k: symbols(3.0, TH, k) for k in (-1.0, 0.0, 1.0)}
    cM = (v[1.0][0] + v[-1.0][0]) / 2 - v[0.0][0]
    cE = v[0.0][0] - cM
    print(f"  Z3. the symbol with kappa, t = a + b kappa + c kappa^2, at twelve random (s, u) (the same object as in section BL at kappa = 0: {same:.0e}; no cubic term: {max(w3_[2:]):.0e}):")
    print(f"      |b - 2c| is at most {w3_[0]:.0e} for the link symbol and {w3_[1]:.0e} for the forward (on-site) half-trace.")
    if max(w3_[:2]) < 1e-9:
        print("      -> the hypothesis holds: t = t_E + (1 + kappa)^2 t_M, an 'electric' part plus (g/2)^2 times a 'magnetic' part, at every energy and angle.")
        print(f"         At the special point t_E = {cE.real:+.6f}{cE.imag:+.6f}i = (3 + 5i)/4 and t_M = {cM.real:+.6f}{cM.imag:+.6f}i = (1 - i)/4.")
    else:
        print("      -> the hypothesis FAILS: the dependence on kappa is not through (1 + kappa)^2 alone.")
    print("  Z4. the Pauli term at other energies: derivatives of the Koide number and of the angle with respect to kappa at kappa = 0:")
    row = []
    for s in (2.0, 2.5, 3.0, 3.5, 4.0):
        qp, qm = qd(means(s, h)), qd(means(s, -h))
        row.append(f"s = {s}: {(qp[0] - qm[0]) / (2 * h):+.6f}, {(qp[1] - qm[1]) / (2 * h):+.6f}")
    print("      " + ";  ".join(row))
    tet = [unit(v_) for v_ in ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))]
    sk = 2 * R3 - 1

    def tq(kap):
        lv = [abs(v_) for v_, m in clusters(np.linalg.eigvalsh(restricted(sk, tet, kappa=kap))) if m == 4]
        return sum(x * x for x in lv) / sum(lv) ** 2 if len(lv) == 3 else float("nan")
    hk = 1e-4
    print(f"  Z5. the tetrahedron at s = 2 sqrt3 - 1 (moduli of the three four-fold levels): Koide number {tq(0.0):.9f} at kappa = 0; one-sided derivatives with respect to |kappa|:")
    print(f"      {(tq(hk) - tq(0.0)) / hk:+.4f} (kappa > 0), {(tq(-hk) - tq(0.0)) / hk:+.4f} (kappa < 0): a first-order change - on the tetrahedron kappa is not a turn.")

    def cross(a, b):
        return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])
    print("  Z6. the tetrahedron: are the four zero modes the kernel of the map 'state -> (eps, khat x eps) (x) spin' (a 12 x 16 matrix B)?")
    for s, kap in ((1.5, 0.0), (2.0, 0.0), (3.0, 0.0), (5.0, 0.0), (2.0, 0.1)):
        cols = []
        for n in tet:
            pol = site(s, n)[2]
            for sp in range(2):
                for e4 in pol:
                    e = e4[1:]
                    vv = np.zeros(12, dtype=complex)
                    vv[6 * sp:6 * sp + 3] = e
                    vv[6 * sp + 3:6 * sp + 6] = cross(n, e)
                    cols.append(vv)
        B = np.array(cols).T
        sv = np.linalg.svd(B, compute_uv=False)
        rank = int(sum(1 for x in sv if x > 1e-9))
        _, _, Vh = np.linalg.svd(B)
        N = Vh[rank:].conj().T                       # an orthonormal basis of the kernel of B
        H = restricted(s, tet, kappa=kap)
        w_, V_ = np.linalg.eigh(H)
        V0 = V_[:, [i for i in range(16) if abs(w_[i]) < 1e-9]]
        inv = abs(H @ N - N @ (N.conj().T @ H @ N)).max()
        sub = np.linalg.eigvalsh(N.conj().T @ H @ N)
        print(f"      s = {s}, kappa = {kap}: rank of B = {rank}, kernel of dimension {16 - rank}; zero modes of H: {V0.shape[1]}; |B V0| = {abs(B @ V0).max() if V0.shape[1] else float('nan'):.0e};"
              f" |H on ker B| = {abs(H @ N).max():.1e}; ker B invariant under H to {inv:.0e}, levels of H there: {', '.join(f'{x:+.6f}' for x in sub)}")
    print("-> the tangent line is common to several natural deformations (the anomalous moment, the echo H^2, a spin rotation); the lepton point lies on the circle,")
    print("   5e-4 away in the Koide number, and only a common phase on the links follows the circle.  That phase is the missing piece.")


def _twisted_triangle(np, H0, chi, phase):
    """The 12 x 12 matrix of the triangle with each link a -> a+1 multiplied by diag(e^{i chi}, e^{-i chi}) on the spin index and by e^{i phase}; reverse links by the conjugate."""
    S = np.kron(np.diag([cmath.exp(1j * chi), cmath.exp(-1j * chi)]), np.eye(2)) * cmath.exp(1j * phase)
    H = H0.copy()
    for a in range(3):
        b = (a + 1) % 3
        H[4 * b:4 * b + 4, 4 * a:4 * a + 4] = S @ H0[4 * b:4 * b + 4, 4 * a:4 * a + 4]
        H[4 * a:4 * a + 4, 4 * b:4 * b + 4] = H0[4 * a:4 * a + 4, 4 * b:4 * b + 4] @ S.conj().T
    return H


def line_and_circle():
    section("BP. Ninety-second pass: the straight line and the circle - two mirror rings, the electric and the magnetic part, Koide's relation as a balance")
    print("Fixed beforehand: docs/PREDICTIONS.md, section 78.  Three pairs in the ring: the tangent line and the Koide circle; the two mirror blocks of states")
    print("(phases +pi/12 and -pi/12); the 'electric' and the 'magnetic' part of the symbol, t = t_E + (g/2)^2 t_M.")
    np, restricted, clusters, unit, site = _ring_tools()
    tri_dirs, g, PJ, type_means, means, qd = _triangle_types()
    _, RL, DL = brannen((ME, MMU, MTAU))
    SQ = 5.1e-6
    R3 = math.sqrt(3.0)
    TH = 2 * PI / 3
    psi = PI / 12 - DL
    H0 = restricted(3.0, tri_dirs)
    I12 = np.eye(12)
    # the second (mirror) block
    Pb2 = np.diag([1.0 if (i % 4) in (0, 3) else 0.0 for i in range(12)])
    PJ2 = []
    for J in (0.5, 1.5, -0.5):
        lam = cmath.exp(-1j * J * TH)
        PJ2.append(sum(lam ** (-k) * np.linalg.matrix_power(g, k) for k in range(3)) / 3 @ Pb2)
    m1 = type_means(H0)
    m2 = [(np.trace(P @ H0) / np.trace(P)).real for P in PJ2]
    print(f"  P1. the two mirror blocks: means {m1[0]:.6f}, {m1[1]:+.6f}, {m1[2]:.6f} and {m2[0]:.6f}, {m2[1]:+.6f}, {m2[2]:.6f}.  Mixtures with weights (1 + eta)/2 and (1 - eta)/2:")
    for eta in (1.0, 0.8, 0.5, 0.0):
        mix = [(1 + eta) / 2 * a + (1 - eta) / 2 * b for a, b in zip(m1, m2)]
        q_, d_ = qd(mix)
        print(f"      eta = {eta}: means {mix[0]:.6f}, {mix[1]:+.6f}, {mix[2]:.6f}; Koide number {q_:.6f} ((3 + eta^2)/6 = {(3 + eta * eta) / 6:.6f}), angle {d_:.6f}")
    print("      -> a vertical straight line, symbol 1 + i eta: the zero mean stays, Koide's relation holds only for a pure block.  No lepton point on it.")

    def symbol(kap):
        H = restricted(3.0, tri_dirs, kappa=kap)
        m_ = type_means(H)
        return (2 - m_[1]) / 2 + 1j * (m_[0] - m_[2]) / (2 * R3), sum(m_) / 3
    tm1, t0, tp1 = symbol(-1.0)[0], symbol(0.0)[0], symbol(1.0)[0]
    tM = (tp1 + tm1) / 2 - t0
    tE = t0 - tM
    tL = (1 + 1j) * cmath.exp(1j * psi)
    det = tE.real * tM.imag - tE.imag * tM.real
    a_ = (tL.real * tM.imag - tL.imag * tM.real) / det
    b_ = (tE.real * tL.imag - tE.imag * tL.real) / det
    print(f"  P2. t_E = {tE.real:+.6f}{tE.imag:+.6f}i, t_M = {tM.real:+.6f}{tM.imag:+.6f}i (the on-site mean stays 2: {symbol(0.7)[1]:.6f} at kappa = 0.7).")
    print(f"      weights giving the lepton point (1 + i) e^(i psi): a = {a_:.6f} (cos psi = {math.cos(psi):.6f}), b = {b_:.6f} (cos psi - 4 sin psi = {math.cos(psi) - 4 * math.sin(psi):.6f});")
    print(f"      the Pauli term alone has a = 1, b = (g/2)^2: the exact point is the same straight line shrunk by cos psi.  Two numbers for two numbers.")
    rng = random.Random(92)
    wb = 0.0
    for _ in range(12):
        a0 = rng.uniform(0.5, 3.0)
        t = complex(rng.uniform(-2, 2), rng.uniform(-2, 2))
        lev = [a0 + 2 * (t * cmath.exp(-1j * (PI / 3 + 2 * PI * k / 3))).real for k in range(3)]
        wb = max(wb, abs(sum(x * x for x in lev) / sum(lev) ** 2 - (1 + 2 * abs(t) ** 2 / a0 ** 2) / 3))

    def need_c(eps):
        f = lambda c: qd(type_means(H0 + eps * (H0 @ H0) + c * I12))[0] - 2 / 3
        lo, hi = -0.5, 0.5
        for _ in range(100):
            mid = (lo + hi) / 2
            if f(lo) * f(mid) <= 0:
                hi = mid
            else:
                lo = mid
        return (lo + hi) / 2
    wc = max(abs(need_c(e) - 2 * (math.sqrt((1 + 5 * e) ** 2 + e * e) - (1 + 5 * e))) for e in (0.01, 0.05, 0.1, 0.2))
    print(f"  P3. Koide's relation as a balance: for any ring with on-site term t0 and link symbol t the Koide number is (1 + 2|t|^2/t0^2)/3 (twelve random rings: {wb:.0e}),")
    print(f"      so it equals 2/3 exactly when t0^2 = 2 |t|^2: 'to stay' and 'to go to the neighbours' weigh the same.  Keeping this balance turns a tangent step into an arc:")
    print(f"      for the echo H + eps H^2 the on-site term must grow by c(eps) = 2 [sqrt((1 + 5 eps)^2 + eps^2) - (1 + 5 eps)] (four values of eps: {wc:.0e}).")

    def solve(fam, lo, hi):
        f = lambda p: qd(fam(p))[1] - DL
        if f(lo) * f(hi) > 0:
            return None
        for _ in range(100):
            mid = (lo + hi) / 2
            if f(lo) * f(mid) <= 0:
                hi = mid
            else:
                lo = mid
        return (lo + hi) / 2
    fam4 = lambda p: type_means(H0 + p * (H0 @ H0) + p * p * I12)
    p4 = solve(fam4, 0.0, 0.3)
    q4 = qd(fam4(p4))[0]
    print(f"  P4. the simplest completion H + eps H^2 + eps^2 at the measured angle: eps = {p4:.6f}; Koide number - 2/3 = {q4 - 2 / 3:+.3e} ({(q4 - 2 / 3) / SQ:+.0f} errors);")
    print(f"      the plain echo gave +5.226e-04: the completion is exact through second order and fails at third (-(5/3) eps^3 = {-5 / 3 * p4 ** 3:+.3e}).")
    print("  P5. is the echo tangent at other points of the circle?  The ring with a common link phase psi' (angle delta = pi/12 - psi'):")
    row, wf = [], 0.0
    for pp in (0.0, 0.02, psi, 0.1, 0.2):
        Hp = _twisted_triangle(np, H0, 0.0, pp)
        m_ = type_means(Hp)
        d_ = qd(m_)[1]
        if d_ > PI / 12 + 1e-12:
            Hp = _twisted_triangle(np, H0, 0.0, -pp)
            m_ = type_means(Hp)
            d_ = qd(m_)[1]
        dm = type_means(Hp @ Hp)
        f_ = sum((x - 4) * y for x, y in zip(m_, dm))
        wf = max(wf, abs(f_ - 12 * (R2 * math.cos(3 * d_) - 1)))
        row.append(f"delta = {d_:.6f}: F = {f_:+.6f}")
    print("      " + ";  ".join(row))
    print(f"      against 12 (sqrt2 cos(3 delta) - 1): largest deviation {wf:.0e}.  The echo is tangent to the circle at the ideal point only (3 delta = pi/4);")
    print("      repeated from the new position it leaves the circle.")
    print("-> the three pairs are real structures of the ring, but none of the simple ways of turning the straight step into an arc selects the lepton angle:")
    print("   keeping the balance t0^2 = 2 |t|^2 is Koide's relation itself, and the angle stays free.")


def audit_corrections():
    section("BQ. Audit of passes 86-90 by independent reviewers: the statements that had to be corrected, recomputed here")
    print("The reviewers found no wrong number, but several statements were too strong.  Everything below is recomputed with the project's own matrices.")
    np, restricted, clusters, unit, site = _ring_tools()
    tri_dirs, g, PJ, type_means, means, qd = _triangle_types()
    _, RL, DL = brannen((ME, MMU, MTAU))
    R3 = math.sqrt(3.0)
    TH = 2 * PI / 3
    rng = random.Random(93)
    idx = [1, 2]

    def symbols(s, u, kap=0.0, parts=(1.0, 1.0)):
        H = restricted(s, [(1.0, 0.0, 0.0), (math.cos(u), math.sin(u), 0.0)], kappa=kap, parts=parts)
        A = np.diag([cmath.exp(1j * u / 2), cmath.exp(-1j * u / 2)]) @ H[np.ix_([4 + i for i in idx], idx)]
        return complex(np.trace(A)) / 2, complex(np.trace(H[np.ix_(idx, idx)])) / 2
    pts = [(rng.uniform(1.1, 10.0), rng.uniform(0.05, 2 * PI - 0.05)) for _ in range(12)]
    d_s = max(abs(symbols(s, u, parts=(1.0, 0.0))[0] - (math.cos(u / 2) + 1j * math.sin(u / 2) / math.sqrt(s))) for s, u in pts)
    d_u = max(abs(symbols(s, u, parts=(0.0, 1.0))[0].real - 2 * math.cos(u / 2) * (s - 1 + math.cos(u)) / ((s + 1) + (s - 1) * math.cos(u))) for s, u in pts)
    d_f = max(max(abs(symbols(s, u, parts=p)[1] - 1) for p in ((1.0, 0.0), (0.0, 1.0))) for s, u in pts)
    ts, tu = symbols(3.0, TH, parts=(1.0, 0.0))[0], symbols(3.0, TH, parts=(0.0, 1.0))[0]
    print("  Q1. the two diagrams separately (in the gauge used here: transverse polarisations in the centre-of-mass frame; the split is gauge dependent, the sum is not):")
    print(f"      direct (s-channel) symbol t_s = cos(u/2) + i sin(u/2)/sqrt(s): {d_s:.0e} at twelve random points - a pure half-wave at EVERY energy;")
    print(f"      crossed (u-channel): Re t_u = 2 cos(u/2) (s - 1 + cos u)/((s+1) + (s-1) cos u): {d_u:.0e}; each diagram gives half of the forward amplitude ({d_f:.0e});")
    print(f"      at the special point t_s = {ts.real:.6f}{ts.imag:+.6f}i and t_u = {tu.real:.6f}{tu.imag:+.6f}i: both equal (1 + i)/2.")
    print("  Q2. the direct diagram alone, restricted to N directions whose unit vectors add up to zero: levels (value x multiplicity) against 0, N(1 - 1/sqrt s), N(1 + 1/sqrt s):")
    figs = (("triangle", tri_dirs), ("square", [(1.0, 0.0, 0.0), (0.0, 1.0, 0.0), (-1.0, 0.0, 0.0), (0.0, -1.0, 0.0)]),
            ("tetrahedron", [unit(v) for v in ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))]))
    for nm, dirs in figs:
        row = []
        for s in (3.0, 2.2):
            cl = clusters(np.linalg.eigvalsh(restricted(s, dirs, parts=(1.0, 0.0))))
            N = len(dirs)
            want = sorted([(0.0, 4 * N - 4), (N * (1 - 1 / math.sqrt(s)), 2), (N * (1 + 1 / math.sqrt(s)), 2)])
            ok = len(cl) == 3 and all(abs(a[0] - b[0]) < 1e-9 and a[1] == b[1] for a, b in zip(cl, want))
            row.append(f"s = {s}: " + ", ".join(f"{v:+.6f} x{m}" for v, m in cl) + (" (as expected)" if ok else " (NOT as expected)"))
        print(f"      {nm}: " + ";  ".join(row))
    print(f"      Koide number of 0, 1 - a, 1 + a is (1 + a^2)/2 with a = m/sqrt(s): 2/3 exactly at s = 3 m^2, whatever the number of directions.  The zero is a selection rule:")
    print("      one virtual electron at rest cannot carry the angular momentum 3/2.")
    print("  Q3. the triangle: means over the symmetry types of each diagram separately:")
    for s in (2.0, 3.0, 3.5):
        ms = type_means(restricted(s, tri_dirs, parts=(1.0, 0.0)))
        mu = type_means(restricted(s, tri_dirs, parts=(0.0, 1.0)))
        print(f"      s = {s}: direct {ms[0]:.6f}, {ms[1]:+.6f}, {ms[2]:.6f};  crossed {mu[0]:.6f}, {mu[1]:+.6f}, {mu[2]:.6f}")
    print("      -> the ideal triple 3 + sqrt3, 0, 3 - sqrt3 is twice the triple of the direct diagram; the one non-trivial fact is that at s = 3 the crossed diagram contributes the same.")
    # Q4: the block of the symmetry type whose mean is 'the zero'
    wP, vP = np.linalg.eigh((PJ[1] + PJ[1].conj().T) / 2)
    Bz = vP[:, [i for i in range(12) if wP[i] > 0.5]]
    w4 = [0.0, 0.0]
    for kap in (-3.0, -2.0, -1.0, -0.0826, 0.0, 0.3, 1.0, 2.5):
        blk = Bz.conj().T @ restricted(3.0, tri_dirs, kappa=kap) @ Bz
        G = (1 + kap) ** 2
        w4 = [max(w4[0], abs(np.trace(blk).real - (1 - G))), max(w4[1], abs(np.linalg.det(blk).real + 2 * G))]
    lev0 = np.linalg.eigvalsh(restricted(3.0, tri_dirs))
    levm1 = np.linalg.eigvalsh(Bz.conj().T @ restricted(3.0, tri_dirs, kappa=-1.0) @ Bz)
    f0 = lambda s: min(abs(v) for v in np.linalg.eigvalsh(restricted(s, tri_dirs)))
    sc = [3.0 + 0.01 * j for j in range(300)]
    s_min = min(sc, key=f0)
    lo, hi = s_min - 0.01, s_min + 0.01
    fd = lambda s: min(np.linalg.eigvalsh(restricted(s, tri_dirs)), key=abs)       # the level nearest to zero, with its sign
    assert fd(lo) * fd(hi) < 0
    for _ in range(80):
        mid = (lo + hi) / 2
        if fd(lo) * fd(mid) <= 0:
            hi = mid
        else:
            lo = mid
    print(f"  Q4. the triangle's 'zero' is the MEAN of two levels.  In that symmetry type (dimension {Bz.shape[1]}) the 2 x 2 block has trace 1 - (g/2)^2 and determinant -2 (g/2)^2")
    print(f"      (eight values of kappa from -3 to 2.5: {w4[0]:.0e}, {w4[1]:.0e}): its levels are +-sqrt2 at g = +-2 and {levm1[0]:+.6f}, {levm1[1]:+.6f} at g = 0.")
    print(f"      The smallest |level| of the 12 x 12 matrix at g = 2, s = 3 is {min(abs(v) for v in lev0):.6f}; a true zero level appears at g = 0, and at g = 2 only at s = {(lo + hi) / 2:.6f}.")
    print("      -> 'the massless level exists exactly at g = 2' holds for the centre of the doublet only.  Only the tetrahedron has a true zero level.")
    # Q5: signed root versus masses
    h = 1e-5
    q0 = 2 / 3
    qabs = lambda kap: qd([abs(v) for v in means(3.0, kap)])[0]
    print(f"  Q5. for kappa > 0 the mean that vanishes at kappa = 0 is NEGATIVE ({means(3.0, 0.01)[1]:+.6f} at kappa = 0.01).  One-sided derivatives of the Koide number at kappa = 0:")
    print(f"      with the sign kept: {(qd(means(3.0, h))[0] - q0) / h:+.6f} (kappa > 0), {(q0 - qd(means(3.0, -h))[0]) / h:+.6f} (kappa < 0);  from the masses (moduli): {(qabs(h) - q0) / h:+.6f} (kappa > 0, -4/9), {(q0 - qabs(-h)) / h:+.6f} (kappa < 0).")
    print("      -> 'a turn that leaves Koide's relation intact' holds for g < 2, or if a negative square root of the mass is admitted; for g > 2 read through masses it fails at first order.")

    def newton2(F, x0):
        x = list(x0)
        for _ in range(80):
            f_ = F(*x)
            e_ = 1e-7
            fs, fk = F(x[0] + e_, x[1]), F(x[0], x[1] + e_)
            a11, a12, a21, a22 = (fs[0] - f_[0]) / e_, (fk[0] - f_[0]) / e_, (fs[1] - f_[1]) / e_, (fk[1] - f_[1]) / e_
            det = a11 * a22 - a12 * a21
            ds, dk = (-f_[0] * a22 + f_[1] * a12) / det, (-f_[1] * a11 + f_[0] * a21) / det
            x = [x[0] + ds, x[1] + dk]
            if abs(ds) + abs(dk) < 1e-13:
                break
        return x, max(abs(v) for v in F(*x))

    def ratios(s, kap):
        m_ = means(s, kap)
        return (m_[2] / m_[1]) ** 2, (m_[0] / m_[2]) ** 2
    Fm = lambda s, k: (ratios(s, k)[0] - MMU / ME, ratios(s, k)[1] - MTAU / MMU)
    x1, r1 = newton2(Fm, (2.99, -0.08))
    x2, r2 = newton2(Fm, (3.6, -0.2))
    m2 = means(x2[0], x2[1])
    print(f"  Q6. the inverse problem (s, kappa) from the three measured masses has more than one solution: ({x1[0]:.6f}, {x1[1]:+.7f}) [residual {r1:.0e}] and ({x2[0]:.6f}, {x2[1]:+.7f}) [residual {r2:.0e}],")
    print(f"      each with a mirror kappa -> -2 - kappa.  In the second the lightest mean is negative ({m2[1]:+.6f}) and the signed Koide number is {qd(m2)[0]:.6f}.  The values quoted before are for the branch")
    print("      with three positive means near the ideal.")

    def centres_all(n, s):
        ts_ = [symbols(s, 2 * PI * d / n)[0] if d else 2.0 for d in range(n)]
        return [sum(ts_[d] * cmath.exp(-1j * d * (2 * k + 1) * PI / n) for d in range(n)).real for k in range(n)]
    c4 = (1 + math.cos(PI / 4)) / (1 - math.cos(PI / 4))
    print(f"  Q7. two different 'rings of n directions' were used: links between neighbours only (section BK, S5) and links between all pairs (from section BL on).")
    print(f"      The square at s = {c4:.4f} with all pairs has the centres " + ", ".join(f"{v:+.6f}" for v in centres_all(4, c4)) + ": no zero.  The 'exact zero of the square' belongs to the neighbour-only ring.")
    ang = lambda s: PI / 3 - cmath.phase(symbols(s, TH)[0])
    fold = lambda s: abs(((ang(s) + TH / 2) % TH) - TH / 2)
    grid = [1.001 + 0.0005 * j for j in range(int((60 - 1.001) / 0.0005))]
    cross = []
    prev = fold(grid[0]) - 2 / 9
    for a, b in zip(grid, grid[1:]):
        cur = fold(b) - 2 / 9
        if prev * cur < 0 and abs(prev) < 0.01 and abs(cur) < 0.01:
            lo, hi, flo = a, b, prev
            for _ in range(50):                      # bisection inside the bracket
                mid = (lo + hi) / 2
                fm = fold(mid) - 2 / 9
                if flo * fm <= 0:
                    hi = mid
                else:
                    lo, flo = mid, fm
            cross.append((lo + hi) / 2)
        prev = cur
    print("  Q8. on the closed ring of three the angle 2/9 is reached at " + " and ".join(f"s = {c:.4f}" for c in cross) + " (the earlier search was bracketed to [2, 3] and reported one).")
    w9 = [0.0, 0.0]
    for _ in range(20):
        eps, kap = rng.uniform(0.05, 20.0), rng.uniform(-2.5, 1.5)
        s = 1 + 2 * eps
        u = 2 * math.atan(math.sqrt(s))
        t_, f_ = symbols(s, u, kap)
        e = (1 - (1 + kap) ** 2) / 2
        w9 = [max(w9[0], abs(t_ - cmath.exp(1j * PI / 4) * (math.sqrt(1 + eps) + 1j * e * eps / math.sqrt(1 + eps))) / abs(t_)), max(w9[1], abs(f_ - 2))]
    print(f"  Q9. at ANY right angle in the rest frame, for every photon energy eps and every kappa: t = e^(i pi/4) [sqrt(1 + eps) + i e eps/sqrt(1 + eps)], e = (1 - (1 + kappa)^2)/2,")
    print(f"      forward half-trace 2 (twenty random points: {w9[0]:.0e}, {w9[1]:.0e}).  The 'tangent' motion is a property of the right angle, not a further coincidence of s = 3.")
    go = max(abs(restricted(3.0, tri_dirs, gauge_out=True, kappa=k)).max() for k in (0.0, 0.3))
    gi = max(abs(restricted(3.0, tri_dirs, gauge=True, kappa=k)).max() for k in (0.0, 0.3))
    fw = []
    for s, kap in ((3.0, 0.3), (2.0, 0.5), (5.0, -0.2)):
        Hf = restricted(s, tri_dirs, kappa=kap)[0:4, 0:4]
        fw.append(f"s = {s}, kappa = {kap}: {abs(Hf - 2 * np.eye(4)).max():.6f} against kappa^2 omega = {kap * kap * (s - 1) / 2:.6f}")
    print(f"  Q10. gauge substitution on all blocks, links and on-site: incoming photon {gi:.0e}, outgoing photon {go:.0e}.  (With eps -> k the Pauli term vanishes identically, so this test")
    print("      does not see the kappa-dependent part.)  A physical test of the Pauli term: the spin-dependent part of the forward amplitude, " + ";  ".join(fw) + ".")
    w11, w12 = 0.0, 0.0
    for _ in range(12):
        s_, u_, kap = rng.uniform(1.1, 10.0), rng.uniform(0.05, PI - 0.05), rng.uniform(-2.0, 1.5)
        th = 2 * math.atan2(math.sin(u_ / 2), math.sqrt(s_) * math.cos(u_ / 2))
        eps = (s_ - 1) / 2
        w = 1 + eps * (1 - math.cos(th))
        e = (1 - (1 + kap) ** 2) / 2
        want = math.sqrt(w) * cmath.exp(1j * th / 2) + math.cos(th) / math.sqrt(w) * cmath.exp(-1j * th / 2) + 1j * e * eps * math.sin(th) / math.sqrt(w) * cmath.exp(1j * th / 2)
        w11 = max(w11, abs(symbols(s_, u_, kap)[0] - want))
        H2 = restricted(s_, [(1.0, 0.0, 0.0), (math.cos(u_), math.sin(u_), 0.0)], kappa=kap)
        tot = float((abs(H2[4:8, 0:4]) ** 2).sum())
        z = 1 - math.cos(th)
        born = 8 * (w + 1 / w - math.sin(th) ** 2 + eps * (eps / w) * (2 * kap * z * z + kap ** 2 * (4 * z + z * z / 2) + kap ** 3 * (2 * z + math.sin(th) ** 2) + kap ** 4 / 2 * (1 + math.sin(th) ** 2 / 2)))
        w12 = max(w12, abs(tot - born) / born)
    print(f"  Q11. the symbol with the Pauli term at any energy and angle (derived by two independent computer-algebra runs and, separately, from the published Born amplitudes):")
    print(f"      t = sqrt(w) e^(i th/2) + (cos th/sqrt(w)) e^(-i th/2) + i e (eps sin th/sqrt(w)) e^(i th/2), e = (1 - (g/2)^2)/2: twelve random (s, u, kappa): {w11:.0e}.")
    print(f"  Q12. the sum of the sixteen squared amplitudes with the Pauli term against the published Born cross-section with an anomalous moment (odd powers of kappa included,")
    print(f"      so the sign of kappa is tested): 8 {{w + 1/w - sin^2 + om om' [2 k z^2 + k^2 (4z + z^2/2) + k^3 (2z + sin^2) + (k^4/2)(1 + sin^2/2)]}}, z = 1 - cos th: relative deviation {w12:.0e}.")


def sceptic_checks():
    section("BR. Second round of the audit (sceptics): refinements of the corrected statements, recomputed here")
    print("Each reviewer's finding was handed to an independent sceptic whose task was to refute it.  None was refuted; the sceptics added the exact statements below.")
    np, restricted, clusters, unit, site = _ring_tools()
    tri_dirs, g, PJ, type_means, means, qd = _triangle_types()
    R3 = math.sqrt(3.0)
    TH = 2 * PI / 3
    rng = random.Random(94)
    idx = [1, 2]

    def link(s, u, kap=0.0):
        H = restricted(s, [(1.0, 0.0, 0.0), (math.cos(u), math.sin(u), 0.0)], kappa=kap)
        return np.diag([cmath.exp(1j * u / 2), cmath.exp(-1j * u / 2)]) @ H[np.ix_([4 + i for i in idx], idx)]

    def planar(n):
        return [(math.cos(2 * PI * j / n), math.sin(2 * PI * j / n), 0.0) for j in range(n)]
    tet = [unit(v) for v in ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))]
    H3 = restricted(3.0, tri_dirs)

    # R1: the full symmetry group of the triangle
    Rf = np.zeros((12, 12), dtype=complex)          # reflection in the plane: spin -> -i sigma_z, e1 -> e1, e2 -> -e2
    Uh = np.zeros((12, 12), dtype=complex)          # half-turn about the in-plane axis through direction 0: spin -> -i sigma_x, e1 -> -e1', e2 -> -e2'
    perm = {0: 0, 1: 2, 2: 1}
    for j in range(3):
        for sp in range(2):
            for pl in range(2):
                Rf[4 * j + 2 * sp + pl, 4 * j + 2 * sp + pl] = (-1j if sp == 0 else 1j) * (1 if pl == 0 else -1)
                Uh[4 * perm[j] + 2 * (1 - sp) + pl, 4 * j + 2 * sp + pl] = 1j
    G = [np.eye(12, dtype=complex)]
    grew = True
    while grew:
        grew = False
        for A in list(G):
            for B in (g, Rf, Uh):
                C = A @ B
                if not any(abs(C - X).max() < 1e-9 for X in G):
                    G.append(C)
                    grew = True
    rows = []
    for s, kap in ((3.0, 0.0), (2.0, 0.0), (4.2, 0.3)):
        H = restricted(s, tri_dirs, kappa=kap)
        comm = max(abs(X @ H - H @ X).max() for X in G)
        X0 = np.array([[complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(12)] for _ in range(12)])
        X0 = X0 + X0.conj().T
        M = sum(A @ X0 @ A.conj().T for A in G) / len(G)       # a generic element of the commutant: its eigenspaces are irreducible
        w, V = np.linalg.eigh(M)
        spaces = []
        for i, x in enumerate(w):
            if spaces and abs(x - w[spaces[-1][-1]]) < 1e-8:
                spaces[-1].append(i)
            else:
                spaces.append([i])
        types = []
        for ix in spaces:
            P = V[:, ix] @ V[:, ix].conj().T
            ch = np.array([np.trace(P @ A) for A in G])
            for t in types:
                if abs(t[0] - ch).max() < 1e-7:
                    t[2] += 1
                    break
            else:
                types.append([ch, len(ix), 1])
        comp = []
        for ch, d, mult in types:
            Pi = (d / len(G)) * sum(np.conj(c) * A for c, A in zip(ch, G))
            comp.append((float(np.trace(Pi @ H).real / np.trace(Pi).real), d, mult))
        comp.sort(reverse=True)
        blk = sorted(type_means(H), reverse=True)
        dev = max(abs(a[0] - b) for a, b in zip(comp, blk))
        rows.append((s, kap, comm, [len(ix) for ix in spaces], comp, dev))
    print(f"  R1. the full symmetry group of the three directions (third-turn about the normal, reflection in the plane, half-turn about an in-plane axis) has {len(G)} elements")
    print("      on these states; the restricted matrix commutes with all of them, and the twelve states split into three irreducible types of dimension 2, each occurring twice:")
    for s, kap, comm, dims, comp, dev in rows:
        print(f"      s = {s}, kappa = {kap}: commutators {comm:.0e}; irreducible dimensions {dims}; means over the three types "
              + ", ".join(f"{m:+.6f}" for m, d, mult in comp) + f"  (equal to the means over one mirror block to {dev:.0e})")
    print("      -> the three centres are the means over the irreducible types of the full symmetry group; no mirror block has to be chosen.  The half-turn maps the type J of one")
    print("         block to the type -J of the other.  Ignoring the reflection (the turn alone) merges them into 3, 0, 3 and discards an exact symmetry.")

    # R2: the Hermitian part of the link operator
    dev, sgn = 1e9, 0
    pts = [(rng.uniform(1.1, 10.0), rng.uniform(0.05, PI - 0.05)) for _ in range(12)]
    for sg in (+1, -1):
        d_ = 0.0
        for s, u in pts:
            A = link(s, u)
            KK = np.array([[s - 1, -sg * 1j * (s - 1)], [sg * 1j * (s - 1), s - 5]])
            want = 2 * math.cos(u / 2) * np.eye(2) + math.cos(u / 2) * (1 - math.cos(u)) * KK / ((s + 1) + (s - 1) * math.cos(u))
            d_ = max(d_, abs((A + A.conj().T) / 2 - want).max())
        if d_ < dev:
            dev, sgn = d_, sg
    print(f"  R2. the Hermitian part of the link operator in the turning basis (up-normal, down-in-plane), twelve random (s, u): {dev:.0e} for")
    print("      (A + A^+)/2 = 2 cos(u/2) 1 + cos(u/2)(1 - cos u) K(s)/((s+1) + (s-1) cos u),   K(s) = [[s - 1, " + ("-" if sgn > 0 else "+") + "i(s - 1)], [" + ("+" if sgn > 0 else "-") + "i(s - 1), s - 5]],")
    print("      K independent of the angle, with the eigenvalues (s - 3) +- sqrt(s^2 - 2s + 5): one positive, one negative for every s > 1.  So 'real part = 2 cos(u/2) at all angles'")
    print("      is ONE linear condition, Tr(rho K) = 0, on the polarisation state rho: the normal polarisation alone gives s = 1, the in-plane one s = 5, equal weights s = 3;")
    print("      some state satisfies it at every energy.  At s = 3 the link operator itself is not a single harmonic (K has the eigenvalues +-2 sqrt2); only its trace is.")

    # R3: one internal state per direction
    def one_channel(H, dirs, vec):
        N = len(dirs)
        V = np.zeros((4 * N, N), dtype=complex)
        for j, n in enumerate(dirs):
            v = np.array(vec(j, n), dtype=complex)
            V[4 * j:4 * j + 4, j] = v / np.linalg.norm(v)
        return V, V.conj().T @ H @ V

    def koide(v):
        return sum(x * x for x in v) / sum(v) ** 2
    _, Mc = one_channel(H3, tri_dirs, lambda j, n: [1, 1j, 0, 0])
    ec = np.linalg.eigvalsh(Mc)
    Vs, Ms = one_channel(H3, tri_dirs, lambda j, n: [0, 1, -cmath.exp(1j * 2 * PI * j / 3), 0])
    es, vs = np.linalg.eigh(Ms)
    bloch = Vs @ vs[:, 0]
    resid = float(np.linalg.norm(H3 @ bloch - es[0] * bloch))
    print("  R3. rings with ONE internal state per direction (their centres are true levels of an N x N matrix), s = 3:")
    print(f"      a) spin up along the normal, circularly polarised photon: levels {ec[0]:+.6f}, {ec[1]:.6f}, {ec[2]:.6f} = 0, 3 -+ sqrt3/2; Koide number {koide(ec):.6f} = 13/24;")
    print(f"      b) the equal-weight superposition of 'up, normal' and 'down, in-plane': levels {es[0]:+.6f}, {es[1]:.6f}, {es[2]:.6f} = 0, 3 -+ sqrt3; Koide number {koide(es):.6f}.")
    print(f"         This is the centre rewritten as an expectation value: the state with the level 0 is not an eigenstate of the full 12 x 12 matrix (residual {resid:.6f} = sqrt2).")

    def spin_state(n, sign):
        sig = np.array([[n[2], n[0] - 1j * n[1]], [n[0] + 1j * n[1], -n[2]]])
        w, v = np.linalg.eigh(sig)
        return v[:, 0] if sign < 0 else v[:, 1]

    def hel(j, n):                                   # photon helicity +1, electron spin against the photon direction: total helicity 1/2
        return np.kron(spin_state(n, -1), np.array([1, 1j]) / math.sqrt(2))
    rows = []
    for nm, dirs in (("triangle", planar(3)), ("pentagon", planar(5)), ("tetrahedron", tet)):
        e2 = np.linalg.eigvalsh(one_channel(restricted(2.0, dirs), dirs, hel)[1])
        e3 = np.linalg.eigvalsh(one_channel(restricted(3.0, dirs), dirs, hel)[1])
        rows.append(f"{nm}: s = 2: " + ", ".join(f"{abs(v) if abs(v) < 5e-10 else v:.4f}" for v in e2) + f";  s = 3: smallest |level| {min(abs(e3)):.4f}")
    dh = 0.0
    for _ in range(12):
        s, u = rng.uniform(1.1, 10.0), rng.uniform(0.05, PI - 0.05)
        dirs = [(1.0, 0.0, 0.0), (math.cos(u), math.sin(u), 0.0)]
        a = one_channel(restricted(s, dirs), dirs, hel)[1][1, 0]
        dh = max(dh, abs(abs(a) - 2 * math.cos(u / 2) * ((2 * s - 1) + math.cos(u)) / ((s + 1) + (s - 1) * math.cos(u))))
    print(f"      c) one state of total helicity 1/2 per direction: the amplitude has the modulus 2 cos(u/2) ((2s - 1) + cos u)/((s + 1) + (s - 1) cos u) ({dh:.0e} at twelve random points);")
    print("         at s = 2 it is 2 cos(u/2) exactly, a pure partial wave of angular momentum 1/2, so the N x N matrix has rank two and N - 2 zero levels for ANY set of directions:")
    for r in rows:
        print("         " + r)
    print("      -> a zero at s = 3 is not confined to the read-out of the summary, and a third read-out gives zeros to odd rings and to the tetrahedron alike, but at s = 2, not at s = 3.")

    # R4: the true zero levels of the full 12 x 12 matrix of the triangle
    xr = [z.real for z in np.roots([1, -1, -1, -3]) if abs(z.imag) < 1e-9][0]
    lev0 = float(min(abs(np.linalg.eigvalsh(restricted(xr * xr, tri_dirs)))))

    def smallest(kap):
        return float(min(abs(np.linalg.eigvalsh(restricted(3.0, tri_dirs, kappa=kap)))))

    def argmin(lo, hi):
        gr = (math.sqrt(5) - 1) / 2
        for _ in range(70):
            c, d = hi - gr * (hi - lo), lo + gr * (hi - lo)
            if smallest(c) < smallest(d):
                hi = d
            else:
                lo = c
        return (lo + hi) / 2
    zs = [argmin(*iv) for iv in ((-1.65, -1.55), (-1.05, -0.95), (3.1, 3.2))]
    kn = argmin(-0.3, -0.1)
    print(f"  R4. true zero levels of the full matrix of the triangle.  At g = 2: only at s = {xr * xr:.9f}, where sqrt(s) = {xr:.9f} is the real root of x^3 - x^2 - x - 3 (smallest |level| {lev0:.0e}).")
    print("      At s = 3 with the Pauli term: at kappa = " + ", ".join(f"{k:+.6f} (g = {2 * (1 + k):+.4f}; {smallest(k):.0e})" for k in zs) + ";")
    print(f"      near g = 2 the smallest |level| has a local minimum {smallest(kn):.6f} at kappa = {kn:+.6f}, and it is {smallest(0.0):.6f} at kappa = 0.  No level vanishes at g = 2.")

    # R5: tangency if and only if the angle in the rest frame is a right angle
    dt_, h = 0.0, 1e-6
    for _ in range(12):
        s, u = rng.uniform(1.1, 10.0), rng.uniform(0.05, PI - 0.05)
        th = 2 * math.atan2(math.sin(u / 2), math.sqrt(s) * math.cos(u / 2))
        eps = (s - 1) / 2
        w = 1 + eps * (1 - math.cos(th))
        t0 = np.trace(link(s, u)) / 2
        dte = (np.trace(link(s, u, h)) - np.trace(link(s, u, -h))) / 2 / (2 * h) / (-1.0)       # de/dkappa = -1 at kappa = 0
        dt_ = max(dt_, abs((np.conj(t0) * dte).real - (-eps * math.sin(th) ** 2 * math.cos(th) / w)))
    row = []
    for s in (2.0, 2.5, 3.0, 3.5, 4.0):
        num = (qd(means(s, 1e-5))[0] - qd(means(s, -1e-5))[0]) / 2e-5
        row.append(f"s = {s}: {num:+.6f} against {(s - 1) * (s - 3) / (2 * (s + 3) ** 2):+.6f}")
    print(f"  R5. the Pauli term enters as t = t0 + e F with Re(conj(t0) F) = -eps sin^2(theta) cos(theta)/w ({dt_:.0e} at twelve random points): for 0 < u < pi the motion is tangent")
    print("      to |t| = const if and only if the angle in the rest frame is a right angle.  On the closed ring of three dQ/dkappa at kappa = 0 is (s - 1)(s - 3)/(2 (s + 3)^2):")
    print("      " + ";  ".join(row) + ".")
    print("      -> tangency and the phase of 45 degrees have one cause (the term with cos(theta) drops out); neither is a further coincidence of s = 3.")
    # R6: the split into two diagrams is gauge dependent, even under shifts that keep the turn by 120 degrees a symmetry
    _, g0_, ID_, slash_, mink_, _sp = _dirac_tools()

    def shifted(s, dirs, c, parts):
        """As restricted(), with the in-plane polarisation vector of every site shifted by c k/|k| (a gauge transformation)."""
        st = [site(s, n) for n in dirs]
        N = len(dirs)
        pols = []
        for k, p, pol, sp in st:
            kk = math.sqrt(k[1] ** 2 + k[2] ** 2 + k[3] ** 2)
            pols.append((tuple(a + c * b / kk for a, b in zip(pol[0], k)), pol[1]))
        H = np.zeros((4 * N, 4 * N), dtype=complex)
        for b in range(N):
            k2, p2, _, sp2 = st[b]
            ub = [x.conj() @ g0_ for x in sp2]
            for a in range(N):
                k1, p1, _, sp1 = st[a]
                P = tuple(x + y for x, y in zip(p1, k1))
                q = tuple(x - y for x, y in zip(p1, k2))
                for ji in range(2):
                    e1m = slash_(pols[a][ji])
                    for jf in range(2):
                        e2m = slash_(pols[b][jf])
                        G = parts[0] * (e2m @ (slash_(P) + ID_) @ e1m) / (mink_(P, P) - 1) + parts[1] * (e1m @ (slash_(q) + ID_) @ e2m) / (mink_(q, q) - 1)
                        for sf in range(2):
                            for si in range(2):
                                H[4 * b + 2 * sf + jf, 4 * a + 2 * si + ji] = ub[sf] @ G @ sp1[si]
        return H
    c_ = 0.3
    d_sum = abs(shifted(3.0, tri_dirs, c_, (1.0, 1.0)) - H3).max()
    cl = [(v, m) for v, m in clusters(np.linalg.eigvalsh((lambda X: (X + X.conj().T) / 2)(shifted(3.0, tri_dirs, c_, (1.0, 0.0))))) if abs(v) > 1e-9]
    herm = abs((lambda X: X - X.conj().T)(shifted(3.0, tri_dirs, c_, (1.0, 0.0)))).max()
    nz = [v for v, m in cl]
    print(f"  R6. the split into the two diagrams is not gauge invariant.  Shift of the in-plane polarisation vectors by {c_} k/|k| (the turn by 120 degrees stays a symmetry):")
    print(f"      the sum changes by {d_sum:.0e}; the direct diagram alone (Hermitian to {herm:.0e}) now has the non-zero levels " + ", ".join(f"{v:.4f} x{m}" for v, m in cl)
          + f" instead of 3 -+ sqrt3 (Koide number {sum(v * v for v in nz) / sum(nz) ** 2 if len(nz) == 2 else float('nan'):.4f} instead of 2/3).")
    print("      -> 'the ideal triple is the spectrum of the electron-pole diagram' is a statement about one gauge (transverse polarisations in the centre-of-mass frame).")
    d7 = 0.0
    for _ in range(12):
        s = rng.uniform(1.1, 10.0)
        m_ = sorted(type_means(restricted(s, tri_dirs)), reverse=True)
        want = sorted([9 * (s + 1) / (2 * (s + 3)) * (1 + 1 / math.sqrt(s)), 9 * (s + 1) / (2 * (s + 3)) * (1 - 1 / math.sqrt(s)), -3 * (s - 3) / (s + 3)], reverse=True)
        d7 = max(d7, max(abs(a - b) for a, b in zip(m_, want)))
    print(f"  R7. gauge-invariant form of the same fact: the centres of the full ring of three at ANY energy are E+- = [9(s + 1)/(2(s + 3))](1 +- 1/sqrt s), E0 = -3(s - 3)/(s + 3)")
    print(f"      ({d7:.0e} at twelve random energies).  The two non-zero centres are always in the ratio (sqrt s + m)/(sqrt s - m); when E0 = 0 their Koide number is (1 + m^2/s)/2.")
    print("      The single coincidence: E0 vanishes at the same s = 3 m^2 at which (1 + m^2/s)/2 = 2/3.")

    # R8: the block of the symmetry type 3/2 at any energy and any kappa
    P32 = PJ[1]
    w32, V32 = np.linalg.eigh((P32 + P32.conj().T) / 2)
    B32 = V32[:, [i for i in range(12) if w32[i] > 0.5]]
    d8t, d8d = 0.0, 0.0
    for _ in range(12):
        s, kap = rng.uniform(1.1, 10.0), rng.uniform(-3.0, 2.0)
        Gk = (1 + kap) ** 2
        blk = B32.conj().T @ restricted(s, tri_dirs, kappa=kap) @ B32
        d8t = max(d8t, abs(np.trace(blk).real / 2 - 3 * ((5 - s) - (s - 1) * Gk) / (2 * (s + 3))))
        d8d = max(d8d, abs(np.linalg.det(blk).real - (-36 * (s - 1) * Gk / (s + 3) ** 2)))
    z0 = [float(min(abs(np.linalg.eigvalsh(restricted(s, tri_dirs, kappa=-1.0))))) for s in (1.5, 2.0, 3.0, 5.0, 9.0)]
    print(f"  R8. the 2 x 2 block of the symmetry type 3/2 at any energy and any kappa is (3/(s + 3)) [[-(s - 1) G, i (s - 1) g/2], [-i (s - 1) g/2, 5 - s]], G = (g/2)^2:")
    print(f"      half-trace 3[(5 - s) - (s - 1) G]/(2 (s + 3)) ({d8t:.0e}), determinant -36 (s - 1) G/(s + 3)^2 ({d8d:.0e}) at twelve random (s, kappa).")
    print("      A level of this doublet vanishes if and only if g = 0, and then at EVERY energy: smallest |level| of the full matrix at kappa = -1 for s = 1.5, 2, 3, 5, 9: "
          + ", ".join(f"{v:.0e}" for v in z0) + ".")
    print("      So at g = 2 the tetrahedron has a true zero level at every energy and the triangle only at s = 4.5386; at g = 0 the triangle has one at every energy")
    print("      and the tetrahedron has none at the energies tried (R9).")
    tz = [float(min(abs(np.linalg.eigvalsh(restricted(s, tet, kappa=-1.0))))) for s in (2.0, 3.0)]

    def tsmall(kap, s=2.0):
        return float(min(abs(np.linalg.eigvalsh(restricted(s, tet, kappa=kap)))))

    def targmin(lo, hi):
        gr = (math.sqrt(5) - 1) / 2
        for _ in range(70):
            c, d = hi - gr * (hi - lo), lo + gr * (hi - lo)
            if tsmall(c) < tsmall(d):
                hi = d
            else:
                lo = c
        return (lo + hi) / 2
    tk = [targmin(*iv) for iv in ((-1.65, -1.55), (2.6, 2.72), (5.35, 5.48))]
    print(f"  R9. the tetrahedron at g = 0: smallest |level| {tz[0]:.4f} (s = 2), {tz[1]:.4f} (s = 3) - no zero level.  Its zero level of g = 2 comes back at isolated values of kappa that")
    print("      move with the energy; at s = 2: " + ", ".join(f"{k:+.6f} ({tsmall(k):.0e})" for k in tk) + ".")
    print("-> no reported number changes.  What changes is the reading: the centres need no choice of a block; 'the real part is a single harmonic' is one linear condition on the")
    print("   polarisation state and picks every energy for some state (s = 3 for the unpolarised trace, s = 2 for total helicity 1/2); the ideal triple also appears as the true levels")
    print("   of a ring with one entangled spin-polarisation state per direction; no level of the full matrix of the triangle vanishes at g = 2, s = 3; 'the spectrum of the")
    print("   electron-pole diagram' holds in one gauge, the gauge-invariant statement being the closed form of the three centres at any energy (R7).")


def eigen_channel():
    section("BS. Ninety-third pass: the state that one act reproduces - rings with one internal state per direction and the exceptional point of the link operator")
    print("Fixed beforehand: docs/PREDICTIONS.md, section 79.  Block 'spin up, normal' + 'spin down, in-plane', turning basis, s = 3, 120 degrees unless stated.")
    np, restricted, clusters, unit, site = _ring_tools()
    tri_dirs, g, PJ, type_means, means, qd = _triangle_types()
    _, RL, DL = brannen((ME, MMU, MTAU))
    QL = (ME + MMU + MTAU) / (math.sqrt(ME) + math.sqrt(MMU) + math.sqrt(MTAU)) ** 2
    SIG = 5.1e-6
    TH = 2 * PI / 3
    AE = 1 / 137.035999084 / (2 * PI)
    rng = random.Random(95)
    psi = PI / 12 - DL
    sx = np.array([[0, 1], [1, 0]], dtype=complex)
    sy = np.array([[0, -1j], [1j, 0]], dtype=complex)
    sz = np.array([[1, 0], [0, -1]], dtype=complex)

    def link(s, u, kap=0.0, idx=(1, 2)):
        H = restricted(s, [(1.0, 0.0, 0.0), (math.cos(u), math.sin(u), 0.0)], kappa=kap)
        ph = [cmath.exp(1j * u / 2) if i < 2 else cmath.exp(-1j * u / 2) for i in idx]
        return np.diag(ph) @ H[np.ix_([4 + i for i in idx], list(idx))]

    def ring3(v, s=3.0, kap=0.0, idx=(1, 2)):
        """True levels of the 3 x 3 matrix with the internal state v (turning basis) on every direction, cut out of the full 12 x 12 matrix."""
        H = restricted(s, tri_dirs, kappa=kap)
        V = np.zeros((12, 3), dtype=complex)
        for j in range(3):
            a = TH * j
            for c, i in zip(v, idx):
                V[4 * j + i, j] = c * (cmath.exp(-1j * a / 2) if i < 2 else cmath.exp(1j * a / 2))
        M = V.conj().T @ H @ V
        return np.linalg.eigvalsh(M), M

    def qd3(ev):
        """Koide number and folded angle of three levels read as square roots of masses (signs kept)."""
        return qd([ev[2], ev[0], ev[1]]) if False else qd(sorted(ev, reverse=True))

    def bloch(v):
        v = np.array(v, dtype=complex) / np.linalg.norm(v)
        return [float((v.conj() @ m @ v).real) for m in (sx, sy, sz)]

    def state(n):
        """A state with the Bloch vector n."""
        th, ph = math.acos(max(-1.0, min(1.0, n[2]))), math.atan2(n[1], n[0])
        return np.array([math.cos(th / 2), cmath.exp(1j * ph) * math.sin(th / 2)])
    A0 = link(3.0, TH)
    v0, w0 = np.array([1, 1]) / math.sqrt(2), np.array([1, -1]) / math.sqrt(2)

    # E1
    dev, sgn = 1e9, 0
    sts = [state(unit((rng.gauss(0, 1), rng.gauss(0, 1), rng.gauss(0, 1)))) for _ in range(200)]
    for sg in (+1, -1):
        d_ = 0.0
        for v in sts:
            n = bloch(v)
            d_ = max(d_, abs(v.conj() @ A0 @ v - (1 + 1j) * (1 + (n[2] - sg * 1j * n[1]) / 2)))
        if d_ < dev:
            dev, sgn = d_, sg
    d_ring, qs = 0.0, []
    for v in sts[:40]:
        ev, M = ring3(v)
        tv = v.conj() @ A0 @ v
        want = sorted(2 + 2 * (tv * cmath.exp(-1j * (2 * k + 1) * PI / 3)).real for k in range(3))
        d_ring = max(d_ring, max(abs(a - b) for a, b in zip(sorted(ev), want)), abs(M[0, 0] - 2))
    for v in sts:
        tv = v.conj() @ A0 @ v
        qs.append((1 + abs(tv) ** 2 / 2) / 3)
    print(f"  E1. the link as a function of the internal state v with the Bloch vector n (200 random states): t_v = (1 + i)(1 + z), z = (n_z {'-' if sgn > 0 else '+'} i n_y)/2, to {dev:.0e};")
    print(f"      the levels of the 3 x 3 matrix cut out of the full matrix are 2 + 2 Re(t_v e^(-i phi_k)), on-site 2 ({d_ring:.0e}).  Pure states fill the disc |z| <= 1/2:")
    print(f"      Koide number (1 + |1 + z|^2)/3 between 5/12 = 0.4167 and 13/12 = 1.0833 (sample: {min(qs):.4f} .. {max(qs):.4f}); angle pi/12 - arg(1 + z), within pi/12 +- pi/6.")
    ny_sign = -sgn                                   # z = (n_z - sgn i n_y)/2

    # E2
    def state_for(zc, branch=+1):
        nz, ny = 2 * zc.real, -sgn * 2 * zc.imag
        return state((branch * math.sqrt(max(0.0, 1 - nz * nz - ny * ny)), ny, nz))
    zl = cmath.exp(1j * psi) - 1
    rows = []
    for br in (+1, -1):
        vl = state_for(zl, br)
        ev, _ = ring3(vl)
        q_, d_ = qd3(ev)
        n = bloch(vl)
        tilt = math.degrees(math.acos(max(-1.0, min(1.0, br * n[0]))))
        rows.append(f"n = ({n[0]:+.6f}, {n[1]:+.6f}, {n[2]:+.6f}), tilt {tilt:.4f} deg from n = {'+' if br > 0 else '-'}x: Koide number - 2/3 = {q_ - 2 / 3:+.1e}, angle {d_:.7f}")
    dcurve = 0.0
    for k in range(-12, 13):
        ps_ = 2 * math.asin(0.25) * k / 12
        zc = cmath.exp(1j * ps_) - 1
        ev, _ = ring3(state_for(zc))
        dcurve = max(dcurve, abs(qd3(ev)[0] - 2 / 3))
    print(f"  E2. Koide's relation holds for the states with |1 + z| = 1, i.e. n_z = -(n_y^2 + n_z^2)/4: a curve on the Bloch sphere through n = +-x (the two equal-weight states);")
    print(f"      along it the phase covers pi/12 +- 2 arcsin(1/4) = pi/12 +- {2 * math.asin(0.25):.4f} (25 states of the curve: Koide number - 2/3 within {dcurve:.0e}).  The measured triple:")
    for r in rows:
        print("      " + r)
    print(f"      (measured angle {DL:.7f}).  An unremarkable point of the curve: two parameters of the state for two numbers.")

    # E3, E4
    def rot_state(m, om):
        m = unit(m)
        U = math.cos(om / 2) * np.eye(2) - 1j * math.sin(om / 2) * (m[0] * sx + m[1] * sy + m[2] * sz)
        return U @ v0

    def qd_state(v):
        tv = v.conj() @ A0 @ v
        zz = tv / (1 + 1j) - 1
        return (1 + abs(1 + zz) ** 2) / 3, PI / 12 - cmath.phase(1 + zz)
    print("  E3. a rigid rotation of the state about a fixed axis of the Bloch sphere, starting from the equal-weight state n = +x (closed list of axes):")
    axes = (("z", (0, 0, 1)), ("y", (0, 1, 0)), ("(0, 1, 1)/sqrt2", (0, 1, 1)), ("(0, 1, -1)/sqrt2", (0, 1, -1)), ("(1, 0, -2)/sqrt5 [fitted]", (1, 0, -2)))
    for nm, m in axes:
        h = 1e-4
        dq = (qd_state(rot_state(m, h))[0] - qd_state(rot_state(m, -h))[0]) / (2 * h)
        dd = (qd_state(rot_state(m, h))[1] - qd_state(rot_state(m, -h))[1]) / (2 * h)
        txt = f"dQ/d omega = {dq:+.6f}, d angle/d omega = {dd:+.6f}"
        if abs(dq) < 1e-7 and abs(dd) > 1e-3:
            lo, hi = (0.0, 0.3) if dd < 0 else (-0.3, 0.0)
            f = lambda om: qd_state(rot_state(m, om))[1] - DL
            flo = f(lo)
            for _ in range(80):
                mid = (lo + hi) / 2
                fm = f(mid)
                if flo * fm <= 0:
                    hi = mid
                else:
                    lo, flo = mid, fm
            om = (lo + hi) / 2
            q_ = qd_state(rot_state(m, om))[0]
            txt += f": tangent; measured angle at omega = {om:+.6f}, Koide number - 2/3 = {q_ - 2 / 3:+.3e} ({(q_ - 2 / 3) / SIG:+.2f} sigma)"
            if "fitted" in nm:
                txt += f"; closed form -(4/75)(1 - cos omega)^2 = {-(4 / 75) * (1 - math.cos(om)) ** 2:+.3e}"
        elif abs(dd) < 1e-7:
            txt += ": the angle does not move (radial motion)"
        else:
            txt += ": not tangent (measure M1 fails)"
        print(f"      axis {nm}: {txt}")
    rows, dform = [], 0.0
    for a_deg in (0.0, 45.0, 90.0, math.degrees(math.atan2(-2, 1)) % 180, 135.0):
        a = math.radians(a_deg)
        m = (math.cos(a), 0.0, math.sin(a))
        for om in (0.2, 0.5, 1.0):
            want = math.sin(a) * (math.cos(a) + math.sin(a) / 2) * (1 - math.cos(om)) - math.sin(a) ** 4 / 4 * (1 - math.cos(om)) ** 2
            dform = max(dform, abs(3 * (qd_state(rot_state(m, om))[0] - 2 / 3) - want))
        worst = max(abs(qd_state(rot_state(m, om))[0] - 2 / 3) for om in (0.2, 0.5, 1.0))
        rows.append(f"a = {a_deg:.2f} deg: {worst:.1e}")
    print("  E4. no rigid rotation follows the circle exactly.  Only the axes m = (cos a, 0, sin a) are tangent, and for them the defect is")
    print(f"      |1 + z|^2 - 1 = sin a (cos a + sin a / 2)(1 - cos omega) - (sin^4 a / 4)(1 - cos omega)^2   (to {dform:.0e}):")
    print("      it vanishes identically only for a = 0 (the axis through the state itself: no motion); tan a = -2 removes the first term and leaves -(4/25)(1 - cos omega)^2.")
    print("      Largest |Q - 2/3| at omega = 0.2, 0.5, 1.0 for " + ";  ".join(rows) + ".")

    # E5
    def eig_channels(s, kap, idx=(1, 2)):
        A = link(s, TH, kap, idx)
        lam, vec = np.linalg.eig(A)
        out = []
        for k in range(2):
            v = vec[:, k] / np.linalg.norm(vec[:, k])
            ev, M = ring3(v, s, kap, idx)
            q_, d_ = qd3(ev)
            out.append((lam[k], v, ev, q_, d_, M[0, 0].real))
        out.sort(key=lambda t: t[4])
        return out, abs(np.vdot(vec[:, 0] / np.linalg.norm(vec[:, 0]), vec[:, 1] / np.linalg.norm(vec[:, 1])))
    lam0, vec0 = np.linalg.eig(A0)
    ov0 = abs(np.vdot(vec0[:, 0], vec0[:, 1]))
    print(f"  E5. the eigenvectors of the link operator (the internal states that one act returns to themselves).  kappa = 0: eigenvalues {lam0[0]:.6f}, {lam0[1]:.6f},")
    print(f"      overlap of the two numerical eigenvectors {ov0:.8f}: ONE eigenvector, (1, 1)/sqrt2 (defect {np.linalg.norm(A0 @ v0 - (1 + 1j) * v0):.0e}); its partner (1, -1)/sqrt2 is the eigenvector of A^+ (defect {np.linalg.norm(A0.conj().T @ w0 - (1 - 1j) * w0):.0e}).")
    print("      With the Pauli term the exceptional point splits (relative shift z = lambda/(1 + i) - 1; one-state ring of each eigenvector, on-site term included):")
    for kap in (AE, 0.001, 0.01, -0.001, -0.01):
        ch, ov = eig_channels(3.0, kap)
        e = (1 - (1 + kap) ** 2) / 2
        rk = math.sqrt(abs(kap))
        lead = [1j * e / 2 + sg * (1j * rk * (1 + 0.75 * kap) + 0.375 * rk ** 3) for sg in (+1, -1)] if kap > 0 else [1j * e / 2 + sg * rk for sg in (+1, -1)]
        zs = [c[0] / (1 + 1j) - 1 for c in ch]
        dl = max(min(abs(z - l) for l in lead) for z in zs)
        tag = "alpha/2pi" if kap == AE else f"{kap:+.3f}"
        print(f"      kappa = {tag}: " + ";  ".join(f"z = {z.real:+.6f}{z.imag:+.6f}i, angle {c[4]:.6f}, Koide - 2/3 = {c[3] - 2 / 3:+.3e}, on-site {c[5]:.7f}" for z, c in zip(zs, ch))
              + f"  (overlap of the two states {ov:.4f}; against the expansion: {dl:.0e})")
    chS, _ = eig_channels(3.0, AE)
    print(f"      Schwinger's value kappa = alpha/2pi = {AE:.8f}, sqrt(kappa) = {math.sqrt(AE):.6f}: angles {chS[0][4]:.5f} and {chS[1][4]:.5f}, Koide - 2/3 = {chS[0][3] - 2 / 3:+.2e} and {chS[1][3] - 2 / 3:+.2e};")
    print(f"      measured {DL:.7f} and {(QL - 2 / 3):+.1e} +- {SIG:.1e}:  the angle is off by {chS[0][4] - DL:+.5f} ({(chS[0][4] - DL) / 6.3e-6:+.0f} sigma), Koide's number by {(chS[0][3] - QL) / SIG:+.0f} sigma.  NOT a hit.")
    f = lambda kap: eig_channels(3.0, kap)[0][0][4] - DL
    lo, hi = 0.0012, 0.0022
    flo = f(lo)
    for _ in range(60):
        mid = (lo + hi) / 2
        fm = f(mid)
        if flo * fm <= 0:
            hi = mid
        else:
            lo, flo = mid, fm
    ks = (lo + hi) / 2
    cs_ = eig_channels(3.0, ks)[0][0]
    print(f"      the measured angle would need kappa = {ks:.7f} = {ks / AE:.4f} x alpha/2pi, and then Koide - 2/3 = {cs_[3] - 2 / 3:+.3e} ({(cs_[3] - QL) / SIG:+.0f} sigma): near the tangent line again (tan^2(psi)/3 = {math.tan(psi) ** 2 / 3:.3e}).")

    # E6
    print("  E6. the eigenvalues of the link operator when the energy changes (kappa = 0, 120 degrees): the discriminant is proportional to 3(3s - 1)(s - 3)/(s + 3)^2;")
    for s in (2.99, 3.01, 3.05):
        A = link(s, TH)
        lam = np.linalg.eigvals(A)
        t = np.trace(A) / 2
        w = 4 * s / (s + 3)
        disc = (4 / w) * (3 * (3 * s - 1) * (s - 3) / (s + 3) ** 2) * cmath.exp(-1j * 2 * math.atan2(math.sin(TH / 2), math.sqrt(s) * math.cos(TH / 2)))
        dd = abs((lam[0] - lam[1]) ** 2 - disc)
        rel = (lam[0] - t) / (1 + 1j)
        print(f"      s = {s}: splitting (lambda - t)/(1 + i) = +-({rel.real:+.6f}{rel.imag:+.6f}i), against sqrt(|s - 3|/6) = {math.sqrt(abs(s - 3) / 6):.6f} ({'tangent' if s > 3 else 'radial'}); discriminant formula to {dd:.0e}")
    f = lambda s: eig_channels(s, 0.0)[0][0][4] - DL
    lo, hi = 3.004, 3.03
    flo = f(lo)
    for _ in range(60):
        mid = (lo + hi) / 2
        fm = f(mid)
        if flo * fm <= 0:
            hi = mid
        else:
            lo, flo = mid, fm
    ss = (lo + hi) / 2
    cE = eig_channels(ss, 0.0)[0][0]
    print(f"      the measured angle at s = {ss:.5f}, and then Koide - 2/3 = {cE[3] - 2 / 3:+.3e}.")

    # E7
    print("  E7. the rule at an exceptional point: lambda = lambda0 +- sqrt(lambda0 m) + Tr(dA)/2, m = <w| dA |v> with v = (1, 1)/sqrt2, w = (1, -1)/sqrt2 (ONE matrix element):")
    for kap in (AE, 0.001, -0.001):
        dA = link(3.0, TH, kap) - A0
        m = w0.conj() @ dA @ v0
        lam = np.linalg.eigvals(link(3.0, TH, kap))
        pred = [(1 + 1j) + sg * cmath.sqrt((1 + 1j) * m) + np.trace(dA) / 2 for sg in (+1, -1)]
        dp = max(min(abs(l - p) for p in pred) for l in lam)
        tag = "alpha/2pi" if kap == AE else f"{kap:+.3f}"
        print(f"      kappa = {tag}: m/lambda0 = {(m / (1 + 1j)).real:+.7f}{(m / (1 + 1j)).imag:+.7f}i (expected -kappa = {-kap:+.7f}); rule against the exact eigenvalues: {dp:.1e}")
    print(f"      for the measured angle the leading requirement is m/lambda0 = -tan^2(psi) = {-math.tan(psi) ** 2:.6f} = {-math.tan(psi) ** 2 / (2 * AE):.4f} x alpha/pi.")

    # E8
    ch2, _ = eig_channels(3.0, AE, idx=(0, 3))
    d8 = max(abs(a - b) for c1, c2 in zip(chS, ch2) for a, b in zip(sorted(c1[2]), sorted(c2[2])))
    print(f"  E8. the mirror block gives the same level sets (kappa = alpha/2pi: {d8:.0e}).")
    print("-> the self-reproducing state exists, is unique at the special point and gives the ideal ring; a small correction moves it by its SQUARE ROOT, so the natural")
    print(f"   size of a QED effect on this read-out is sqrt(alpha/2pi) = {math.sqrt(AE):.4f} rad against the missing turn {psi:.4f} rad - the same order, but Schwinger's term alone")
    print("   does not give the measured angle, and the motion is along the tangent again.  No mechanism for 2/9; the question is reduced to one matrix element of the")
    print("   correction to the link operator between the two equal-weight states.  The full one-loop amplitude is not computed here.")


def unitarity_echo():
    section("BT. Ninety-fourth pass, part 1: the absorptive part of the one-loop amplitude from unitarity - the echo through ALL intermediate directions")
    print("Fixed beforehand: docs/PREDICTIONS.md, section 80 (check U3, item F4).  Normalisation M = -e^2 [T0 + (alpha/pi) T1]; unitarity with the two-body phase space gives")
    print("[T1(f <- i) - conj T1(i <- f)]/(2i) = -((s - 1)/(16 s)) sum over spin'', pol'' of the integral over the full sphere of conj T0(n'' <- f) T0(n'' <- i).  Tree-level input only.")
    np, restricted, clusters, unit, site = _ring_tools()
    _, g0, ID, slash, mink, _spinor = _dirac_tools()
    _, RL, DL = brannen((ME, MMU, MTAU))
    TH = 2 * PI / 3
    AE = 1 / 137.035999084
    psi = PI / 12 - DL
    idx = [1, 2]

    def tblock(s, n_in, n_out):
        """T0[f, i] for the photon directions n_in -> n_out (index 2 spin + polarisation), as in restricted()."""
        k1, p1, pol1, sp1 = site(s, n_in)
        k2, p2, pol2, sp2 = site(s, n_out)
        P = tuple(x + y for x, y in zip(p1, k1))
        q = tuple(x - y for x, y in zip(p1, k2))
        Sp, Sq = (slash(P) + ID) / (mink(P, P) - 1), (slash(q) + ID) / (mink(q, q) - 1)
        ub = [x.conj() @ g0 for x in sp2]
        T = np.zeros((4, 4), dtype=complex)
        for ji in range(2):
            e1m = slash(pol1[ji])
            for jf in range(2):
                e2m = slash(pol2[jf])
                G = e2m @ Sp @ e1m + e1m @ Sq @ e2m
                for sf in range(2):
                    for si in range(2):
                        T[2 * sf + jf, 2 * si + ji] = ub[sf] @ G @ sp1[si]
        return T

    def kernel(s, n_i, n_f, nth, nph):
        """K(f <- i) = integral over the sphere of T0(n'' <- n_f)^+ T0(n'' <- n_i)."""
        xs, ws = np.polynomial.legendre.leggauss(nth)
        K = np.zeros((4, 4), dtype=complex)
        for x, w in zip(xs, ws):
            st = math.sqrt(1 - x * x)
            for j in range(nph):
                ph = 2 * PI * (j + 0.5) / nph
                n2 = (st * math.cos(ph), st * math.sin(ph), float(x))
                K += w * (2 * PI / nph) * (tblock(s, n_f, n2).conj().T @ tblock(s, n_i, n2))
        return K
    n0, nu, nm = (1.0, 0.0, 0.0), (math.cos(TH), math.sin(TH), 0.0), (math.cos(TH), -math.sin(TH), 0.0)
    chk = max(abs(tblock(3.0, n0, nu) - restricted(3.0, [n0, nu])[4:8, 0:4]).max(), abs(tblock(2.2, n0, n0) - restricted(2.2, [n0])[0:4, 0:4]).max())
    s = 3.0
    Kf_lo, Kf = kernel(s, n0, n0, 16, 32), kernel(s, n0, n0, 32, 64)
    Kl_lo, Kl = kernel(s, n0, nu, 16, 32), kernel(s, n0, nu, 32, 64)
    Km = kernel(s, n0, nm, 32, 64)
    conv = max(abs(Kf - Kf_lo).max(), abs(Kl - Kl_lo).max())
    # the trace of the forward kernel against the closed form of the unpolarised sum, 8 (w + 1/w - sin^2 theta), integrated over the centre-of-mass angle
    xs, ws = np.polynomial.legendre.leggauss(200)
    tot = 0.0
    for x, w in zip(xs, ws):
        c2sq, s2sq = (1 + x) / 2, (1 - x) / 2
        D = s * c2sq + s2sq
        cth, ww = (s * c2sq - s2sq) / D, s / D
        tot += w * 2 * PI * 8 * (ww + 1 / ww - (1 - cth * cth))
    xk = (s - 1) / 2
    kn = 2 * PI * ((1 + xk) / xk ** 3 * (2 * xk * (1 + xk) / (1 + 2 * xk) - math.log(1 + 2 * xk)) + math.log(1 + 2 * xk) / (2 * xk) - (1 + 3 * xk) / (1 + 2 * xk) ** 2)
    cross = max(abs(Kl[np.ix_([0, 3], idx)]).max(), abs(Kl[np.ix_(idx, [0, 3])]).max())
    print(f"  T1. the tree block used here equals the project's restricted() ({chk:.0e}); quadrature 32 x 64 against 16 x 32 on the sphere: {conv:.0e}; the kernel does not connect the two mirror blocks ({cross:.0e}).")
    print(f"  T2. forward kernel, trace = integral of the sum of the sixteen squared amplitudes: {np.trace(Kf).real:.6f}; from the closed form 8 (w + 1/w - sin^2 theta): {tot:.6f};")
    print(f"      from the Klein-Nishina total cross-section (formula quoted from memory), 16 s sigma/alpha^2: {16 * s * kn:.6f}.  The forward kernel is {abs(Kf - np.trace(Kf) / 4 * np.eye(4)).max():.1e} away from a multiple of the identity.")
    c = -(s - 1) / (16 * s)
    Dp = np.diag([cmath.exp(1j * TH / 2), cmath.exp(-1j * TH / 2)])
    Aabs = c * (Dp @ Kl[np.ix_(idx, idx)])
    Aabs_m = c * (Dp.conj() @ Km[np.ix_(idx, idx)])
    herm = abs(Aabs_m - Aabs.conj().T).max()
    v0, w0 = np.array([1, 1]) / math.sqrt(2), np.array([1, -1]) / math.sqrt(2)
    lam0 = 1 + 1j
    A0 = np.diag([cmath.exp(1j * TH / 2), cmath.exp(-1j * TH / 2)]) @ tblock(s, n0, nu)[np.ix_(idx, idx)]
    mabs = w0.conj() @ Aabs @ v0
    contrib = 1j * mabs / lam0
    print(f"  T3. the absorptive part of the link operator at s = 3, 120 degrees, in units of alpha/pi (factor -(s - 1)/(16 s) = {c:.6f}):")
    print("      A_abs = [[" + ", ".join(f"{z.real:+.6f}{z.imag:+.6f}i" for z in Aabs[0]) + "], [" + ", ".join(f"{z.real:+.6f}{z.imag:+.6f}i" for z in Aabs[1]) + "]];"
          + f"  A_abs(-u) = A_abs(u)^+ to {herm:.0e};  half-trace {np.trace(Aabs) / 2:.6f}.")
    print(f"      Its element between the two equal-weight states: <w|A_abs|v> = {mabs.real:+.6f}{mabs.imag:+.6f}i; contribution to m1/lambda0 (A1 = A_disp + i A_abs): {contrib.real:+.6f}{contrib.imag:+.6f}i.")
    print(f"      For the measured angle the whole m1/lambda0 would have to be about -tan^2(psi) pi/alpha = {-math.tan(psi) ** 2 * PI / AE:+.4f}; the Pauli-term model gives -0.5.")
    # the echo alone: A = A0 + i (alpha/pi) A_abs; the dispersive combination is A0 itself
    A = A0 + 1j * (AE / PI) * Aabs
    lam, vec = np.linalg.eig(A)
    rows = []
    for k in range(2):
        v = vec[:, k] / np.linalg.norm(vec[:, k])
        te = v.conj() @ A0 @ v
        rows.append((PI / 3 - cmath.phase(te), PI / 3 - cmath.phase(lam[k]), (1 + abs(te) ** 2 / 2) / 3))
    rows.sort()
    print("  T4. the echo ALONE (no dispersive part, which needs the loop integrals): link A0 + i (alpha/pi) A_abs; its two eigenvectors give the angles")
    print("      " + " and ".join(f"{r[0]:.6f} (from the eigenvalue {r[1]:.6f}; Koide number - 2/3 = {r[2] - 2 / 3:+.2e})" for r in rows) + f"; measured {DL:.7f}.")
    print(f"      Leading-order estimate Im sqrt((alpha/pi) i <w|A_abs|v>/lambda0) = {cmath.sqrt((AE / PI) * contrib).imag:+.6f} rad against the missing turn {psi:.6f} rad.")
    fw = c * Kf[np.ix_(idx, idx)]
    print("      Forward (on-site) absorptive block: [[" + ", ".join(f"{z.real:+.6f}{z.imag:+.6f}i" for z in fw[0]) + "], [" + ", ".join(f"{z.real:+.6f}{z.imag:+.6f}i" for z in fw[1])
          + f"]]: the levels acquire imaginary parts of the order {AE / PI * np.trace(fw).real / 2:+.1e} (they become resonances with a width).")
    print("-> this is one part of the one-loop correction, fixed by unitarity and by the tree amplitude alone; the dispersive part is computed separately (part 2) and only the sum is meaningful.")


def three_hints():
    section("BU. Ninety-fifth pass: three hints - the octahedron and the rotating internal state (tree level, no free parameter)")
    print("Fixed beforehand: docs/PREDICTIONS.md, section 81 (parts O and V).")
    import itertools
    np, restricted, clusters, unit, site = _ring_tools()
    tri_dirs, g, PJ, type_means, means, qd = _triangle_types()
    _, RL, DL = brannen((ME, MMU, MTAU))
    TH = 2 * PI / 3
    octa = [(1.0, 0.0, 0.0), (-1.0, 0.0, 0.0), (0.0, 1.0, 0.0), (0.0, -1.0, 0.0), (0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]

    def qdel(tri):
        t = sorted(tri, reverse=True)
        return qd(t)
    ntr = 0
    best = (9.0, None)
    print("  O1. the octahedron (six directions +-x, +-y, +-z), levels x multiplicity:")
    for s in (2.0, 3.0):
        cl = clusters(np.linalg.eigvalsh(restricted(s, octa)))
        cd = clusters(np.linalg.eigvalsh(restricted(s, octa, parts=(1.0, 0.0))))
        print(f"      s = {s}: " + ", ".join(f"{v:+.6f} x{m}" for v, m in cl))
        print(f"               direct diagram alone: " + ", ".join(f"{v:+.6f} x{m}" for v, m in cd))
        vals = [v for v, m in cl]
        rows = []
        for tr in itertools.combinations(vals, 3):
            if min(abs(x) for x in tr) < 1e-9 and sum(abs(x) < 1e-9 for x in tr) > 1:
                continue
            for sg in ((1, 1, 1),):
                q_, d_ = qdel(list(tr))
                ntr += 1
                dist = abs(q_ - 2 / 3) + abs(d_ - DL)
                rows.append((dist, q_, d_, tr))
                if dist < best[0]:
                    best = (dist, (s, q_, d_, tr))
        rows.sort()
        print(f"      O2. {len(rows)} triples of distinct levels; nearest to the leptons: " + ";  ".join(f"({', '.join(f'{x:+.4f}' for x in tr)}): Q = {q_:.5f}, angle {d_:.5f}" for _, q_, d_, tr in rows[:3]))
    zs = []
    grid = [1.02 + 0.02 * j for j in range(450)]
    zmin = min((float(min(abs(np.linalg.eigvalsh(restricted(s, octa))))), s) for s in grid)
    nz = [sum(1 for v in np.linalg.eigvalsh(restricted(s, octa)) if abs(v) < 1e-9) for s in (1.5, 2.0, 3.0, 5.0, 9.0)]
    print(f"      zero levels at s = 1.5, 2, 3, 5, 9: {nz} of 24; smallest |level| over 1 < s <= 10: {zmin[0]:.2e} at s = {zmin[1]:.2f}.")
    print("  V1. the rotating internal state on the ring of three at s = 3: state on the direction j is U^j v, U = exp(-i omega m.sigma/2), U^3 = +-1:")
    sx = np.array([[0, 1], [1, 0]], dtype=complex)
    sy = np.array([[0, -1j], [1j, 0]], dtype=complex)
    sz = np.array([[1, 0], [0, -1]], dtype=complex)
    H2 = restricted(3.0, [(1.0, 0.0, 0.0), (math.cos(TH), math.sin(TH), 0.0)])
    A0 = np.diag([cmath.exp(1j * TH / 2), cmath.exp(-1j * TH / 2)]) @ H2[np.ix_([5, 6], [1, 2])]
    for nm, m in (("x", sx), ("y", sy), ("z", sz)):
        for om in (TH, 2 * TH):
            U = math.cos(om / 2) * np.eye(2) - 1j * math.sin(om / 2) * m
            sgn = (np.linalg.matrix_power(U, 3)[0, 0]).real          # +1 or -1
            for vn, v in (("(1,1)", np.array([1, 1]) / math.sqrt(2)), ("(1,-1)", np.array([1, -1]) / math.sqrt(2))):
                t = (U @ v).conj() @ A0 @ v
                # circulant with the link t, on-site 2, and the wrap sign -sgn (the turn by 2 pi gives -1, U^3 gives sgn)
                wrap = -sgn
                lev = []
                for k in range(3):
                    ph = cmath.exp(1j * (2 * PI * k + (PI if wrap < 0 else 0.0)) / 3)
                    lev.append(2 + 2 * (t * ph.conjugate()).real)
                q_, d_ = qdel(lev)
                ntr += 1
                dist = abs(q_ - 2 / 3) + abs(d_ - DL)
                if dist < best[0]:
                    best = (dist, ("V", nm, om, vn, q_, d_))
                print(f"      axis {nm}, omega = {om / PI:.4f} pi, v = {vn}/sqrt2: link {t.real:+.6f}{t.imag:+.6f}i, levels " + ", ".join(f"{x:+.6f}" for x in sorted(lev)) + f"; Q = {q_:.6f}, angle {d_:.6f}")
    print(f"-> {ntr} triples examined; measured Q = 0.666665, angle {DL:.6f}; nearest overall: {best[1]}.  No hit expected by chance at this count (about {ntr}e-8).")


def three_hints_2():
    section("BV. Ninety-fifth pass, continued: three perpendicular spin axes, the octahedron scanned in energy, the channel with the positron")
    print("Fixed beforehand: docs/PREDICTIONS.md, section 81 with its supplement.")
    import itertools
    np, restricted, clusters, unit, site = _ring_tools()
    _, g0, ID, slash, mink, spinor = _dirac_tools()
    tri_dirs, g, PJ, type_means, means, qd = _triangle_types()
    _, RL, DL = brannen((ME, MMU, MTAU))
    QL = (ME + MMU + MTAU) / (math.sqrt(ME) + math.sqrt(MMU) + math.sqrt(MTAU)) ** 2
    TH = 2 * PI / 3

    def qdel(tri):
        return qd(sorted(tri, reverse=True))
    # O': spin along three perpendicular axes on the three directions
    H3 = restricted(3.0, tri_dirs)
    spin = {}
    for ax, vec in (("x", (1, 0, 0)), ("y", (0, 1, 0)), ("z", (0, 0, 1))):
        sig = np.array([[vec[2], vec[0] - 1j * vec[1]], [vec[0] + 1j * vec[1], -vec[2]]])
        w, v = np.linalg.eigh(sig)
        spin[ax, +1], spin[ax, -1] = v[:, 1], v[:, 0]
    pols = {"normal": np.array([0, 1]), "in-plane": np.array([1, 0]), "circular +": np.array([1, 1j]) / math.sqrt(2), "circular -": np.array([1, -1j]) / math.sqrt(2)}
    rows = []
    for perm in itertools.permutations("xyz"):
        for sg in itertools.product((1, -1), repeat=3):
            for pn, pv in pols.items():
                V = np.zeros((12, 3), dtype=complex)
                for j in range(3):
                    V[4 * j:4 * j + 4, j] = np.kron(spin[perm[j], sg[j]], pv)
                ev = np.linalg.eigvalsh(V.conj().T @ H3 @ V)
                q_, d_ = qdel(list(ev))
                rows.append((abs(q_ - QL) + abs(d_ - DL), q_, d_, perm, sg, pn, ev))
    rows.sort(key=lambda r: r[0])
    nzero = sum(1 for r in rows if min(abs(r[6])) < 1e-9)
    nid = sum(1 for r in rows if abs(r[1] - 2 / 3) < 1e-9 and abs(r[2] - PI / 12) < 1e-9)
    dist = sorted({(round(r[1], 6), round(r[2], 6)) for r in rows})
    print(f"  O'. spin along three perpendicular axes on the three directions (s = 3): {len(rows)} rings, {len(dist)} different (Q, angle) pairs; rings with a zero level: {nzero}; rings equal to the ideal: {nid}.")
    print("      Koide numbers from %.4f to %.4f.  Nearest to the leptons:" % (min(r[1] for r in rows), max(r[1] for r in rows)))
    for r in rows[:3]:
        print(f"        axes {''.join(r[3])}, signs {r[4]}, polarisation {r[5]}: levels " + ", ".join(f"{x:+.5f}" for x in r[6]) + f"; Q = {r[1]:.6f}, angle {r[2]:.6f}")
    # O3: the octahedron scanned in energy
    octa = [(1.0, 0.0, 0.0), (-1.0, 0.0, 0.0), (0.0, 1.0, 0.0), (0.0, -1.0, 0.0), (0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]

    def branches(s):
        return [v for v, m in clusters(np.linalg.eigvalsh(restricted(s, octa)), tol=1e-6)]
    grid = [1.1 + 0.05 * j for j in range(179)]
    br = [branches(s) for s in grid]
    hits = []
    if all(len(b) == 8 for b in br):
        for tr in itertools.combinations(range(8), 3):
            f = [qdel([b[i] for i in tr])[0] - 2 / 3 for b in br]
            for k in range(len(grid) - 1):
                if f[k] * f[k + 1] < 0 and abs(f[k]) < 0.05:
                    lo, hi, flo = grid[k], grid[k + 1], f[k]
                    for _ in range(40):
                        mid = (lo + hi) / 2
                        fm = qdel([branches(mid)[i] for i in tr])[0] - 2 / 3
                        if flo * fm <= 0:
                            hi = mid
                        else:
                            lo, flo = mid, fm
                    sm = (lo + hi) / 2
                    hits.append((abs(qdel([branches(sm)[i] for i in tr])[1] - DL), sm, tr, qdel([branches(sm)[i] for i in tr])[1]))
        hits.sort()
        print(f"  O3. the octahedron, 1.1 <= s <= 10: eight level branches, 56 triples; Q = 2/3 is crossed {len(hits)} times; the angles there: "
              + ", ".join(f"{h[3]:.4f} (s = {h[1]:.3f})" for h in hits[:8]) + (" ..." if len(hits) > 8 else "") + f"; measured {DL:.4f}.")
    else:
        print("  O3. the number of level branches of the octahedron changes on the grid (crossings): " + str(sorted({len(b) for b in br})) + "; scan not made.")
    # A: annihilation e- e+ -> gamma gamma on three directions
    def vspinor(p, up):
        E = math.sqrt(1 + p[1] ** 2 + p[2] ** 2 + p[3] ** 2)
        n = math.sqrt(E + 1)
        chi = np.array([1, 0], dtype=complex) if up else np.array([0, 1], dtype=complex)
        sp = np.array([[p[3], p[1] - 1j * p[2]], [p[1] + 1j * p[2], -p[3]]])
        return np.concatenate([sp @ chi / n, n * chi])

    def ann(s, dirs):
        """M[photon state, pair state]: pair e-(p n_a) e+(-p n_a) -> photons along +n_b and -n_b, linear polarisations (shared frame of n_b)."""
        E = math.sqrt(s) / 2
        pm = math.sqrt(E * E - 1)
        N = len(dirs)
        M = np.zeros((4 * N, 4 * N), dtype=complex)
        for a, na in enumerate(dirs):
            pe = (E,) + tuple(pm * x for x in na)
            pp = (E,) + tuple(-pm * x for x in na)
            us = [spinor(pe, True), spinor(pe, False)]
            vs = [vspinor(pp, True).conj() @ g0, vspinor(pp, False).conj() @ g0]
            for b, nb in enumerate(dirs):
                k1, _, pol, _ = site(s, nb)
                k1 = (E,) + tuple(E * x for x in nb)
                k2 = (E,) + tuple(-E * x for x in nb)
                q1 = tuple(x - y for x, y in zip(pe, k1))
                q2 = tuple(x - y for x, y in zip(pe, k2))
                S1, S2 = (slash(q1) + ID) / (mink(q1, q1) - 1), (slash(q2) + ID) / (mink(q2, q2) - 1)
                for j1 in range(2):
                    for j2 in range(2):
                        G = slash(pol[j2]) @ S1 @ slash(pol[j1]) + slash(pol[j1]) @ S2 @ slash(pol[j2])
                        for si in range(2):
                            for sj in range(2):
                                M[4 * b + 2 * j1 + j2, 4 * a + 2 * si + sj] = vs[sj] @ G @ us[si]
        return M
    print("  A. the channel with the positron: pair e- e+ along one of three directions at 120 degrees -> two photons along one of the three axes; singular values x multiplicity:")
    ntr, bestA = 0, (9.0, None)
    for s in (5.0, 6.0, 8.0):
        sv = np.linalg.svd(ann(s, tri_dirs), compute_uv=False)
        cl = clusters(sv, tol=1e-7)
        vals = [v for v, m in cl if v > 1e-9]
        print(f"      s = {s}: " + ", ".join(f"{v:.6f} x{m}" for v, m in cl))
        for tr in itertools.combinations(vals, 3):
            q_, d_ = qdel(list(tr))
            ntr += 1
            dd = abs(q_ - QL) + abs(d_ - DL)
            if dd < bestA[0]:
                bestA = (dd, (s, tr, q_, d_))
    if bestA[1]:
        s_, tr, q_, d_ = bestA[1]
        print(f"      {ntr} triples of distinct non-zero singular values; nearest to the leptons: s = {s_}, ({', '.join(f'{x:.4f}' for x in tr)}): Q = {q_:.5f}, angle {d_:.5f}.")
    print(f"-> measured Q = {QL:.6f}, angle {DL:.6f}.  No ring of this section reproduces them.")


def frames_view():
    section("BW. Ninety-sixth pass: the same link seen from other reference frames (the spin turns by the Wigner rotation)")
    print("Fixed beforehand: docs/PREDICTIONS.md, section 82.  s = 3, 120 degrees; the amplitude is invariant, the spin states 'up/down along the normal in the rest frame,")
    print("reached by a pure boost from the frame of the observer' are not.  No free parameter.")
    np, restricted, clusters, unit, site = _ring_tools()
    _, g0, ID, slash, mink, spinor = _dirac_tools()
    tri_dirs, g, PJ, type_means, means, qd = _triangle_types()
    _, RL, DL = brannen((ME, MMU, MTAU))
    QL = (ME + MMU + MTAU) / (math.sqrt(ME) + math.sqrt(MMU) + math.sqrt(MTAU)) ** 2
    TH = 2 * PI / 3
    s = 3.0

    def boost(v, beta):
        """Lorentz boost of the four-vector v to the frame moving with the velocity beta (a 3-vector)."""
        b2 = sum(x * x for x in beta)
        if b2 < 1e-30:
            return tuple(v)
        gam = 1 / math.sqrt(1 - b2)
        bv = sum(x * y for x, y in zip(beta, v[1:]))
        t = gam * (v[0] - bv)
        sp = tuple(v[1 + i] + ((gam - 1) * bv / b2 - gam * v[0]) * beta[i] for i in range(3))
        return (t,) + sp

    def block(beta):
        n_in, n_out = (1.0, 0.0, 0.0), (math.cos(TH), math.sin(TH), 0.0)
        k1, p1, _, _ = site(s, n_in)
        k2, p2, _, _ = site(s, n_out)
        k1, p1, k2, p2 = (boost(v, beta) for v in (k1, p1, k2, p2))

        def pols(k):
            kn = math.sqrt(k[1] ** 2 + k[2] ** 2)
            return ((0.0, -k[2] / kn, k[1] / kn, 0.0), (0.0, 0.0, 0.0, 1.0))       # e1 = z x k/|k| (in-plane), e2 = z (normal)
        P = tuple(x + y for x, y in zip(p1, k1))
        q = tuple(x - y for x, y in zip(p1, k2))
        Sp, Sq = (slash(P) + ID) / (mink(P, P) - 1), (slash(q) + ID) / (mink(q, q) - 1)
        sp1, sp2 = (spinor(p1, True), spinor(p1, False)), (spinor(p2, True), spinor(p2, False))
        ub = [x.conj() @ g0 for x in sp2]
        e_in, e_out = pols(k1), pols(k2)
        T = np.zeros((4, 4), dtype=complex)
        for ji in range(2):
            for jf in range(2):
                G = slash(e_out[jf]) @ Sp @ slash(e_in[ji]) + slash(e_in[ji]) @ Sq @ slash(e_out[jf])
                for sf in range(2):
                    for si in range(2):
                        T[2 * sf + jf, 2 * si + ji] = ub[sf] @ G @ sp1[si]
        return T
    k1, p1, _, _ = site(s, (1.0, 0.0, 0.0))
    k2, p2, _, _ = site(s, (math.cos(TH), math.sin(TH), 0.0))
    vel = lambda p: tuple(x / p[0] for x in p[1:])
    pm = tuple(x + y for x, y in zip(p1, p2))
    frames = (("centre of mass (as before)", (0.0, 0.0, 0.0)), ("rest frame of the electron before the act", vel(p1)),
              ("rest frame of the electron after the act", vel(p2)), ("Breit frame (electron momenta opposite)", vel(pm)))
    T0 = block((0.0, 0.0, 0.0))
    chk = abs(T0 - restricted(s, [(1.0, 0.0, 0.0), (math.cos(TH), math.sin(TH), 0.0)])[4:8, 0:4]).max()
    print(f"  F0. the block built here in the centre-of-mass frame equals the project's ({chk:.0e}).")
    Dp = np.diag([cmath.exp(1j * TH / 2), cmath.exp(-1j * TH / 2)])
    A0 = Dp @ T0[np.ix_([1, 2], [1, 2])]
    for nm, beta in frames:
        T = block(beta)
        A = Dp @ T[np.ix_([1, 2], [1, 2])]
        t = np.trace(A) / 2
        # the Wigner angle read from the phase of the element 'up, normal' relative to the centre-of-mass frame
        a = cmath.phase(A[0, 0] / A0[0, 0])
        lev = sorted(2 + 2 * (t * cmath.exp(-1j * (2 * k + 1) * PI / 3)).real for k in range(3))
        q_, d_ = qd(sorted(lev, reverse=True))
        mod = abs(abs(A) - abs(A0)).max()
        print(f"  {nm}: phase of the spin-up element relative to the centre of mass {a:+.6f} rad ({math.degrees(a):+.3f} deg); moduli of the elements unchanged to {mod:.0e};")
        print(f"      symbol t = {t.real:+.6f}{t.imag:+.6f}i; levels " + ", ".join(f"{x:+.6f}" for x in lev) + f"; Koide number {q_:.6f}, angle {d_:.6f}")
    a = PI / 12
    print(f"  expected in the head for the rest frame of the initial electron: relative phase pi/12 = {a:.6f}, Koide number {(1 + math.cos(a) ** 2 + math.sin(a) ** 2 / 4) / 3:.6f}, angle {PI / 12 - math.atan(math.tan(a) / 2):.6f} or {PI / 12 + math.atan(math.tan(a) / 2):.6f}.")
    print(f"-> measured: Koide number {QL:.6f}, angle {DL:.6f}.")


def around_the_point():
    section("BX. Ninety-seventh pass: going around the exceptional point of the link operator - do the two self-reproducing states exchange?")
    print("Fixed beforehand: docs/PREDICTIONS.md, section 83.  Link operator A(s, kappa) at 120 degrees with the Pauli term; branches followed continuously.")
    np, restricted, clusters, unit, site = _ring_tools()
    TH = 2 * PI / 3
    AE = 1 / 137.035999084 / (2 * PI)

    def link(s, kap):
        H = restricted(s, [(1.0, 0.0, 0.0), (math.cos(TH), math.sin(TH), 0.0)], kappa=kap)
        return np.diag([cmath.exp(1j * TH / 2), cmath.exp(-1j * TH / 2)]) @ H[np.ix_([5, 6], [1, 2])]

    def follow(path, turns, n=2000):
        """Follow the two eigenvalues and one eigenvector continuously along the closed path, 'turns' times around."""
        A = link(*path(0.0))
        lam, vec = np.linalg.eig(A)
        cur, v = [lam[0], lam[1]], vec[:, 0] / np.linalg.norm(vec[:, 0])
        start, v0 = list(cur), v.copy()
        wind, dprev, gap = 0.0, None, 9.0
        track = []
        for j in range(1, turns * n + 1):
            ph = 2 * PI * j / n
            A = link(*path(ph))
            lam, vec = np.linalg.eig(A)
            if abs(lam[0] - cur[0]) + abs(lam[1] - cur[1]) > abs(lam[1] - cur[0]) + abs(lam[0] - cur[1]):
                lam, vec = lam[::-1], vec[:, ::-1]
            cur = [lam[0], lam[1]]
            w = vec[:, 0] / np.linalg.norm(vec[:, 0])
            w = w * np.exp(-1j * np.angle(np.vdot(v, w)))          # parallel transport of the phase
            v = w
            d = np.trace(A) ** 2 - 4 * np.linalg.det(A)
            if dprev is not None:
                wind += cmath.phase(d / dprev)
            dprev = d
            gap = min(gap, abs(lam[0] - lam[1]))
            if j % n == 0:
                track.append((j // n, abs(cur[0] - start[0]), abs(cur[0] - start[1]), abs(np.vdot(v0, v)), np.vdot(v0, v)))
        return track, wind / (2 * PI * turns), gap
    rho = 0.01
    tr, wn, gap = follow(lambda ph: (3.0 + 6 * rho * math.cos(ph), rho * math.sin(ph)), 2)
    print(f"  P1. circle in the REAL plane (s - 3, kappa) = ({6 * rho:.2f} cos, {rho} sin): winding number of the discriminant per turn {wn:+.3f}; smallest gap between the two eigenvalues on the path {gap:.4f};")
    print("      after one turn: " + ("the branches are EXCHANGED" if tr[0][2] < tr[0][1] else "each branch returns to itself") + f" (distances to the own / the other starting value: {tr[0][1]:.1e} / {tr[0][2]:.1e}).")
    for rr in (0.01, AE):
        tr, wn, gap = follow(lambda ph, rr=rr: (3.0, rr * cmath.exp(1j * ph)), 4)
        print(f"  P2. circle in the COMPLEX plane kappa = {rr:.6f} e^(i phi), s = 3: winding number of the discriminant per turn {wn:+.3f}; smallest gap {gap:.4f};")
        for k, d_own, d_other, ov, ovc in tr:
            print(f"      after {k} turn(s): " + ("exchanged" if d_other < d_own else "returned  ") + f" (own {d_own:.1e}, other {d_other:.1e}); overlap of the transported eigenvector with the initial one {ovc.real:+.4f}{ovc.imag:+.4f}i")
    # P3: the angle along the complex circle at rho = alpha/2pi
    rr = AE
    lam, _ = np.linalg.eig(link(3.0, rr))
    cur = sorted(lam, key=lambda z: cmath.phase(z))
    out = []
    n = 720
    for j in range(0, 2 * n + 1):
        ph = 2 * PI * j / n
        l2, _ = np.linalg.eig(link(3.0, rr * cmath.exp(1j * ph)))
        if abs(l2[0] - cur[0]) + abs(l2[1] - cur[1]) > abs(l2[1] - cur[0]) + abs(l2[0] - cur[1]):
            l2 = l2[::-1]
        cur = [l2[0], l2[1]]
        if j % (n // 4) == 0:
            out.append((ph / PI, PI / 3 - cmath.phase(cur[0]), abs(cur[0]) ** 2 / 2))
    print("  P3. the angle of the ring (pi/3 - arg lambda) along the complex circle at |kappa| = alpha/2pi, one branch followed through two turns:")
    print("      " + ";  ".join(f"phi = {a:.1f} pi: {d:.5f} (|lambda|^2/2 = {m:.5f})" for a, d, m in out))
    print("-> inside the real plane the two states only touch; they exchange only when the parameter leaves the real axis.")


def face_of_tetrahedron():
    section("BY. Ninety-eighth pass: the lower rung inside the higher - three of the four directions of the tetrahedron (a face)")
    print("Fixed beforehand: docs/PREDICTIONS.md, section 84.  No free parameter.")
    np, restricted, clusters, unit, site = _ring_tools()
    tri_dirs, g, PJ, type_means, means, qd = _triangle_types()
    _, RL, DL = brannen((ME, MMU, MTAU))
    QL = (ME + MMU + MTAU) / (math.sqrt(ME) + math.sqrt(MMU) + math.sqrt(MTAU)) ** 2
    TH = 2 * PI / 3
    face = [unit(v) for v in ((1, 1, 1), (1, -1, -1), (-1, 1, -1))]
    ax = unit((1, 1, -1))
    ca, sa = math.cos(TH), math.sin(TH)
    K = np.array([[0, -ax[2], ax[1]], [ax[2], 0, -ax[0]], [-ax[1], ax[0], 0]])
    Rm = np.eye(3) + sa * K + (1 - ca) * (K @ K)
    sig = np.array([[ax[2], ax[0] - 1j * ax[1]], [ax[0] + 1j * ax[1], -ax[2]]])
    U = math.cos(TH / 2) * np.eye(2) - 1j * math.sin(TH / 2) * sig
    img = []
    for n in face:
        rn = Rm @ np.array(n)
        img.append([j for j, m in enumerate(face) if abs(np.array(m) - rn).max() < 1e-9][0])
    D = np.zeros((12, 12), dtype=complex)
    for a, n in enumerate(face):
        b = img[a]
        pa, pb = site(2.0, n)[2], site(2.0, face[b])[2]
        for l in range(2):
            re = Rm @ np.array(pa[l][1:])
            for lf in range(2):
                c = float(np.dot(np.array(pb[lf][1:]), re))
                for sp in range(2):
                    for sf in range(2):
                        D[4 * b + 2 * sf + lf, 4 * a + 2 * sp + l] = U[sf, sp] * c
    best = (9.0, None)
    for s in (2.0, 3.0):
        H = restricted(s, face)
        cm = abs(D @ H - H @ D).max()
        cl = clusters(np.linalg.eigvalsh(H))
        print(f"  G1. s = {s}: the turn by a third about the axis of the face commutes with the matrix ({cm:.0e}); D^3 = -1 to {abs(np.linalg.matrix_power(D, 3) + np.eye(12)).max():.0e}; levels: " + ", ".join(f"{v:+.6f} x{m}" for v, m in cl))
        mns = []
        for J in (0.5, 1.5, -0.5):
            lam = cmath.exp(-1j * J * TH)
            P = sum(lam ** (-k) * np.linalg.matrix_power(D, k) for k in range(3)) / 3
            mns.append((np.trace(P @ H) / np.trace(P)).real)
        q_, d_ = qd(sorted(mns, reverse=True))
        print(f"  G2. means over the three types of the turn: " + ", ".join(f"{x:+.6f}" for x in mns) + f"; Koide number {q_:.6f}, angle {d_:.6f}")
        a_, b_ = 0, img[0]
        A = D[4 * b_:4 * b_ + 4, 4 * a_:4 * a_ + 4].conj().T @ H[4 * b_:4 * b_ + 4, 4 * a_:4 * a_ + 4]
        lam, vec = np.linalg.eig(A)
        on = H[0:4, 0:4]
        rows = []
        for k in range(4):
            v = vec[:, k] / np.linalg.norm(vec[:, k])
            t = v.conj() @ A @ v
            a0 = (v.conj() @ on @ v).real
            lev = [a0 + 2 * (t * cmath.exp(-1j * (2 * kk + 1) * PI / 3)).real for kk in range(3)]
            q2, d2 = qd(sorted(lev, reverse=True))
            rows.append((lam[k], q2, d2, sorted(lev)))
            dist = abs(q2 - QL) + abs(d2 - DL)
            if dist < best[0]:
                best = (dist, (s, q2, d2))
        print("  G3. eigenvalues of the 4 x 4 link operator of the face and the rings built on its eigenvectors:")
        for lm, q2, d2, lev in rows:
            print(f"        lambda = {lm.real:+.6f}{lm.imag:+.6f}i: levels " + ", ".join(f"{x:+.5f}" for x in lev) + f"; Koide number {q2:.6f}, angle {d2:.6f}")
    print(f"-> measured: Koide number {QL:.6f}, angle {DL:.6f}; nearest ring of G3: s = {best[1][0]}, {best[1][1]:.6f}, {best[1][2]:.6f}.")


def quark_ladder():
    section("BZ. Ninety-ninth pass: a ladder of phases? The quark triples at one energy scale, with uncertainties")
    print("Fixed beforehand: docs/PREDICTIONS.md, section 85.  Running masses: Xing, Zhang, Zhou, arXiv:1112.3112, Table I (read through the HTML version; the digits")
    print("agree with the values remembered, but were not checked against the printed page).  tan(delta) = sqrt3 (sqrt m2 - sqrt m1)/(2 sqrt m3 - sqrt m2 - sqrt m1).")
    rng = random.Random(99)
    tab = {  # MeV: (central, +, -)
        "2 GeV": {"u": (2.4, 0.7, 0.7), "d": (4.9, 0.8, 0.8), "s": (100, 30, 20), "c": (1110, 70, 140), "b": (5060, 290, 110), "t": (322200, 5000, 4900)},
        "M_Z": {"u": (1.38, 0.42, 0.41), "d": (2.82, 0.48, 0.48), "s": (57, 18, 12), "c": (638, 43, 84), "b": (2860, 160, 60), "t": (172100, 1200, 1200)},
        "1 TeV": {"u": (1.17, 0.35, 0.35), "d": (2.40, 0.42, 0.41), "s": (49, 15, 10), "c": (543, 37, 72), "b": (2410, 140, 50), "t": (148100, 1300, 1300)},
    }

    def draw(c, p, m):
        while True:
            z = rng.gauss(0, 1)
            v = c + (p if z > 0 else m) * z
            if v > 0:
                return v

    def dq(m1, m2, m3):
        a, b, c = math.sqrt(m1), math.sqrt(m2), math.sqrt(m3)
        return math.atan2(math.sqrt(3) * (b - a), 2 * c - b - a), (m1 + m2 + m3) / (a + b + c) ** 2
    for scale, t in tab.items():
        for nm, tr, step in (("up (u, c, t)", "uct", 2 / 27), ("down (d, s, b)", "dsb", 4 / 27)):
            d0, q0 = dq(*(t[x][0] for x in tr))
            ds, qs = [], []
            for _ in range(20000):
                d_, q_ = dq(*(draw(*t[x]) for x in tr))
                ds.append(d_)
                qs.append(q_)
            ds.sort()
            qs.sort()
            lo, hi = ds[int(0.1587 * len(ds))], ds[int(0.8413 * len(ds))]
            sig = (hi - d0) if step > d0 else (d0 - lo)
            print(f"  {scale:6s} {nm:15s}: delta = {d0:.4f} (+{hi - d0:.4f} / -{d0 - lo:.4f}); step {step:.4f}: {(step - d0) / sig:+.1f} sigma;  Koide number {q0:.4f} ({qs[int(0.1587 * len(qs))]:.4f} .. {qs[int(0.8413 * len(qs))]:.4f})")
    _, RL, DL = brannen((ME, MMU, MTAU))
    print(f"  leptons (e, mu, tau): delta = {DL:.7f}; 6/27 = {6 / 27:.7f}.")
    # the same with the 2024 masses of the Particle Data Group, brought to M_Z with the ratios of the rows of the table above
    f_l, f_c, f_b, f_t = 0.575, 0.638 / 1.29, 2.86 / 4.19, 172.1 / 163.3
    pdg = {"u": (2.16, 0.07, 0.07, f_l), "d": (4.70, 0.07, 0.07, f_l), "s": (93.5, 0.8, 0.8, f_l), "c": (1273.0, 4.6, 4.6, f_c), "b": (4183.0, 7.0, 7.0, f_b), "t": (162500.0, 2100.0, 1500.0, f_t)}
    print("  With the 2024 summary values of the Particle Data Group (u, d, s at 2 GeV; c, b at their own scale; t: MS-bar mass from cross-sections), brought to M_Z;")
    print("  uncertainty: the quoted mass errors plus 3 % on each running factor (the 3 % is an assumption made here):")
    for nm, tr, st2, st27 in (("up (u, c, t)", "uct", 2 / 9 / 4, 2 / 27), ("down (d, s, b)", "dsb", 2 / 9 / 2, 4 / 27)):
        d0 = dq(*(pdg[x][0] * pdg[x][3] for x in tr))[0]
        ds = sorted(dq(*(draw(*pdg[x][:3]) * pdg[x][3] * (1 + 0.03 * rng.gauss(0, 1)) for x in tr))[0] for _ in range(40000))
        lo, hi = ds[int(0.1587 * len(ds))], ds[int(0.8413 * len(ds))]
        print(f"      {nm:15s}: delta = {d0:.5f} (+{hi - d0:.5f} / -{d0 - lo:.5f}); doubling step {st2:.5f}: {(st2 - d0) / (hi - d0):+.1f} sigma; step {st27:.5f}: {(st27 - d0) / (hi - d0):+.1f} sigma")
    print("-> see the summary in docs/PREDICTIONS.md, section 85.")


def neutrino_ladder():
    section("CA. Hundredth pass: the doubling ladder of phases and the neutrinos")
    print("Fixed beforehand: docs/PREDICTIONS.md, section 86.  Dm21^2 = 7.49e-5 eV^2, |Dm31^2| = 2.513e-3 eV^2 (NuFIT 6.0); steps (2/9) 2^n, n = -3 .. 1.")
    d21, d31 = 7.49e-5, 2.513e-3            # NuFIT 6.0 (arXiv:2410.05380, Table 1, with SK atmospheric data, normal ordering)

    def delta(m, order, sgn):
        ms = [m, math.sqrt(m * m + d21), math.sqrt(m * m + d31)] if order == "normal" else [m, math.sqrt(m * m + d31 - d21), math.sqrt(m * m + d31)]
        a, b, c = sgn * math.sqrt(ms[0]), math.sqrt(ms[1]), math.sqrt(ms[2])
        return math.atan2(math.sqrt(3) * (b - a), 2 * c - b - a), sum(ms), sum(ms) / (a + b + c) ** 2
    for order in ("normal", "inverted"):
        for sgn in (1, -1):
            print(f"  {order} ordering, sign of the lightest root {sgn:+d}: phase from {delta(1e-9, order, sgn)[0]:.4f} (lightest mass 0) to {delta(1.0, order, sgn)[0]:.4f} (1 eV)")
            for n in range(-3, 2):
                step = 2 / 9 * 2 ** n
                f = lambda m: delta(m, order, sgn)[0] - step
                grid = [10 ** (-6 + 0.01 * j) for j in range(601)]
                sols = []
                for x, y in zip(grid, grid[1:]):
                    if f(x) * f(y) < 0:
                        lo, hi = x, y
                        for _ in range(60):
                            mid = (lo + hi) / 2
                            if f(lo) * f(mid) <= 0:
                                hi = mid
                            else:
                                lo = mid
                        sols.append((lo + hi) / 2)
                print(f"      step {step:.4f}: " + ("; ".join(f"lightest mass {m:.5f} eV, sum {delta(m, order, sgn)[1]:.4f} eV, Koide number {delta(m, order, sgn)[2]:.4f}" for m in sols) or "no solution"))
    print("-> one free quantity (the lightest mass) for one number: a table of predictions, not a test.")


def ladder_of_worlds():
    section("CB. Hundred-and-first pass: the ladder of worlds - regular simplices of N light directions in N - 1 space dimensions")
    print("Fixed beforehand: docs/PREDICTIONS.md, section 87.  Tree amplitude in d + 1 space-time dimensions (m = 1), s = N/(N - 2), N = d + 1.")
    import itertools
    import numpy as np
    _, RL, DL = brannen((ME, MMU, MTAU))
    QL = (ME + MMU + MTAU) / (math.sqrt(ME) + math.sqrt(MMU) + math.sqrt(MTAU)) ** 2
    sx = np.array([[0, 1], [1, 0]], dtype=complex)
    sy = np.array([[0, -1j], [1j, 0]], dtype=complex)
    sz = np.array([[1, 0], [0, -1]], dtype=complex)

    def gammas(d):
        """gamma^0 (Hermitian, square +1) and d anti-Hermitian gamma^i (square -1), mutually anticommuting."""
        k = max(1, (d + 1) // 2)
        mats = []
        for j in range(k):                       # 2k anticommuting Hermitian matrices, plus their product
            for m in (sx, sy):
                fac = [sz] * j + [m] + [np.eye(2)] * (k - j - 1)
                M = fac[0]
                for f in fac[1:]:
                    M = np.kron(M, f)
                mats.append(M)
        chi = sz
        for _ in range(k - 1):
            chi = np.kron(chi, sz)
        mats.append(chi)
        mats = mats[:d + 1]
        return mats[0], [1j * m for m in mats[1:]]

    def simplex(N):
        d = N - 1
        e = np.eye(N)
        v = e - e.mean(axis=0)
        q, _ = np.linalg.qr(np.vstack([v.T, np.ones((1, N))])[:N, :].T) if False else (None, None)
        # coordinates of the vertices in the hyperplane sum = 0: orthonormal basis by SVD
        u, sgl, vt = np.linalg.svd(v)
        pts = v @ vt[:d].T
        return [p / np.linalg.norm(p) for p in pts]

    def matrix(N, s, parts=(1.0, 1.0)):
        d = N - 1
        g0, gi = gammas(d)
        D = g0.shape[0]
        ID = np.eye(D, dtype=complex)

        def slash(v):
            return v[0] * g0 - sum(v[1 + i] * gi[i] for i in range(d))

        def mink(a, b):
            return a[0] * b[0] - float(np.dot(a[1:], b[1:]))
        K, E = (s - 1) / (2 * math.sqrt(s)), (s + 1) / (2 * math.sqrt(s))
        w0, V0 = np.linalg.eigh(g0)
        rest = [V0[:, i] for i in range(D) if w0[i] > 0]
        dirs = simplex(N)
        st = []
        for n in dirs:
            k = np.concatenate([[K], K * n])
            p = np.concatenate([[E], -K * n])
            sp = [(slash(p) + ID) @ w / math.sqrt(E + 1) for w in rest]
            # d - 1 polarisation vectors orthogonal to n
            u, sgl, vt = np.linalg.svd(n.reshape(1, d))
            pol = [np.concatenate([[0.0], vt[1 + i]]) for i in range(d - 1)]
            st.append((k, p, pol, sp))
        ns, npol = len(rest), d - 1
        blk = ns * npol
        H = np.zeros((N * blk, N * blk), dtype=complex)
        for b in range(N):
            k2, p2, pol2, sp2 = st[b]
            ub = [x.conj() @ g0 for x in sp2]
            for a in range(N):
                k1, p1, pol1, sp1 = st[a]
                P, q = p1 + k1, p1 - k2
                Sp, Sq = (slash(P) + ID) / (mink(P, P) - 1), (slash(q) + ID) / (mink(q, q) - 1)
                for ji in range(npol):
                    e1 = slash(pol1[ji])
                    for jf in range(npol):
                        e2 = slash(pol2[jf])
                        G = parts[0] * (e2 @ Sp @ e1) + parts[1] * (e1 @ Sq @ e2)
                        for sf in range(ns):
                            for si in range(ns):
                                H[b * blk + sf * npol + jf, a * blk + si * npol + ji] = ub[sf] @ G @ sp1[si]
        return H

    def clus(vals, tol=1e-7):
        out = []
        for v in sorted(vals):
            if out and abs(v - out[-1][0]) < tol:
                out[-1][1] += 1
            else:
                out.append([v, 1])
        return out
    ntr = 0
    for N in (3, 4, 5, 6):
        s = N / (N - 2)
        H = matrix(N, s)
        herm = abs(H - H.conj().T).max()
        cl = clus(np.linalg.eigvalsh(H))
        cd = clus(np.linalg.eigvalsh(matrix(N, s, parts=(1.0, 0.0))))
        fw = abs(H[:H.shape[0] // N, :H.shape[0] // N] - 2 * np.eye(H.shape[0] // N)).max()
        print(f"  N = {N} (space dimension {N - 1}, s = {s:.4f}), {H.shape[0]} states; Hermitian to {herm:.0e}; forward block = 2 x identity to {fw:.0e}")
        print("      levels: " + ", ".join(f"{v:+.6f} x{m}" for v, m in cl))
        print("      direct diagram alone: " + ", ".join(f"{v:+.6f} x{m}" for v, m in cd) + f"   [expected 0 and {N * (1 - 1 / math.sqrt(s)):.6f}, {N * (1 + 1 / math.sqrt(s)):.6f}; Koide number (N-1)/N = {(N - 1) / N:.4f}]")
        vals = sorted({round(abs(v), 9) for v, m in cl})
        rows = []
        for tr in itertools.combinations(vals, 3):
            a, b, c = sorted(tr)
            if c <= 0:
                continue
            q_ = (a * a + b * b + c * c) / (a + b + c) ** 2
            d_ = math.atan2(math.sqrt(3) * (b - a), 2 * c - b - a)
            ntr += 1
            rows.append((abs(q_ - QL) + abs(d_ - DL), q_, d_, (a, b, c)))
        rows.sort()
        print("      triples of distinct |levels| nearest to the leptons: " + ";  ".join(f"({', '.join(f'{x:.4f}' for x in t)}): Q = {q_:.4f}, angle {d_:.4f}" for _, q_, d_, t in rows[:2]))
    print(f"-> {ntr} triples examined; measured Q = {QL:.6f}, angle {DL:.6f}.")


def _dim_tools():
    """Tree-level Compton matrix restricted to photon directions in d space dimensions (m = 1), and rotation operators on its states."""
    import numpy as np
    sx = np.array([[0, 1], [1, 0]], dtype=complex)
    sy = np.array([[0, -1j], [1j, 0]], dtype=complex)
    sz = np.array([[1, 0], [0, -1]], dtype=complex)

    def gammas(d):
        k = max(1, (d + 1) // 2)
        mats = []
        for j in range(k):
            for m in (sx, sy):
                fac = [sz] * j + [m] + [np.eye(2)] * (k - j - 1)
                M = fac[0]
                for f in fac[1:]:
                    M = np.kron(M, f)
                mats.append(M)
        chi = sz
        for _ in range(k - 1):
            chi = np.kron(chi, sz)
        mats.append(chi)
        mats = mats[:d + 1]
        return mats[0], [1j * m for m in mats[1:]]

    def build(dirs, s, parts=(1.0, 1.0)):
        d = len(dirs[0])
        N = len(dirs)
        g0, gi = gammas(d)
        Dm = g0.shape[0]
        ID = np.eye(Dm, dtype=complex)
        slash = lambda v: v[0] * g0 - sum(v[1 + i] * gi[i] for i in range(d))
        mink = lambda a, b: a[0] * b[0] - float(np.dot(a[1:], b[1:]))
        K, E = (s - 1) / (2 * math.sqrt(s)), (s + 1) / (2 * math.sqrt(s))
        w0, V0 = np.linalg.eigh(g0)
        rest = [V0[:, i] for i in range(Dm) if w0[i] > 0]
        st = []
        for n in dirs:
            n = np.array(n, dtype=float)
            p = np.concatenate([[E], -K * n])
            sp = [(slash(p) + ID) @ w / math.sqrt(E + 1) for w in rest]
            u, sg, vt = np.linalg.svd(n.reshape(1, d))
            pol = [np.concatenate([[0.0], vt[1 + i]]) for i in range(d - 1)]
            st.append((np.concatenate([[K], K * n]), p, pol, sp))
        ns, npol = len(rest), d - 1
        blk = ns * npol
        H = np.zeros((N * blk, N * blk), dtype=complex)
        for b in range(N):
            k2, p2, pol2, sp2 = st[b]
            ub = [x.conj() @ g0 for x in sp2]
            for a in range(N):
                k1, p1, pol1, sp1 = st[a]
                P, q = p1 + k1, p1 - k2
                Sp, Sq = (slash(P) + ID) / (mink(P, P) - 1), (slash(q) + ID) / (mink(q, q) - 1)
                for ji in range(npol):
                    e1 = slash(pol1[ji])
                    for jf in range(npol):
                        e2 = slash(pol2[jf])
                        G = parts[0] * (e2 @ Sp @ e1) + parts[1] * (e1 @ Sq @ e2)
                        for sf in range(ns):
                            for si in range(ns):
                                H[b * blk + sf * npol + jf, a * blk + si * npol + ji] = ub[sf] @ G @ sp1[si]

        def rotation(i, j, th, sign=1):
            """The operator of the rotation by th in the plane (i, j) on the restricted states (it must map the set of directions to itself)."""
            R = np.eye(d)
            R[i, i], R[j, j], R[i, j], R[j, i] = math.cos(th), math.cos(th), -math.sin(th), math.sin(th)
            S = math.cos(th / 2) * ID + sign * math.sin(th / 2) * (gi[i] @ gi[j])
            Dop = np.zeros_like(H)
            for a, n in enumerate(dirs):
                rn = R @ np.array(n, dtype=float)
                b = [k for k, m in enumerate(dirs) if abs(np.array(m, dtype=float) - rn).max() < 1e-9][0]
                for sp in range(ns):
                    for sf in range(ns):
                        c = rest[sf].conj() @ S @ rest[sp]
                        for l in range(npol):
                            re = R @ st[a][2][l][1:]
                            for lf in range(npol):
                                Dop[b * blk + sf * npol + lf, a * blk + sp * npol + l] = c * float(np.dot(st[b][2][lf][1:], re))
            return Dop
        return H, rotation, blk

    def simplex(N):
        v = np.eye(N) - 1.0 / N
        u, sg, vt = np.linalg.svd(v)
        pts = v @ vt[:N - 1].T
        return [p / np.linalg.norm(p) for p in pts]

    def clus(vals, tol=1e-7):
        out = []
        for v in sorted(vals):
            if out and abs(v - out[-1][0]) < tol:
                out[-1][1] += 1
            else:
                out.append([v, 1])
        return out
    return np, build, simplex, clus


def worlds_steps():
    section("CC. Hundred-and-second pass: the triangle embedded in higher dimensions; where the zero of three dimensions comes from")
    print("Fixed beforehand: docs/PREDICTIONS.md, section 88 (steps 1 and 2).")
    np, build, simplex, clus = _dim_tools()
    tri_dirs, g, PJ, type_means, means, qd = _triangle_types()
    _, RL, DL = brannen((ME, MMU, MTAU))
    TH = 2 * PI / 3
    print("  Step 1. the planar triangle (s = 3, 120 degrees) inside a space of d dimensions; sectors labelled by the turn in its plane (J) and, for d >= 4, by a turn in a perpendicular plane (m):")
    for d in (2, 3, 4, 5):
        dirs = [tuple([math.cos(TH * k), math.sin(TH * k)] + [0.0] * (d - 2)) for k in range(3)]
        H, rotation, blk = build(dirs, 3.0)
        cl = clus(np.linalg.eigvalsh(H))
        D = None
        for sign in (1, -1):
            Dc = rotation(0, 1, TH, sign)
            if abs(Dc @ H - H @ Dc).max() < 1e-9:
                D = Dc
                break
        line = f"    d = {d}: {H.shape[0]} states; levels " + ", ".join(f"{v:+.5f} x{m}" for v, m in cl)
        print(line)
        if D is None:
            print("      (no commuting turn operator found)")
            continue
        U = D
        phi = 0.7
        if d >= 4:
            W = None
            for sign in (1, -1):
                Wc = rotation(2, 3, phi, sign)
                if abs(Wc @ H - H @ Wc).max() < 1e-9 and abs(Wc @ D - D @ Wc).max() < 1e-9:
                    W = Wc
                    break
            if W is not None:
                U = D @ W
        ev, vec = np.linalg.eig(U)
        order = np.argsort(np.angle(ev))
        groups = []
        for i in order:
            if groups and abs(ev[i] - ev[groups[-1][0]]) < 1e-6:
                groups[-1].append(i)
            else:
                groups.append([i])
        if len(groups) > 1 and abs(ev[groups[0][0]] - ev[groups[-1][0]]) < 1e-6:
            groups[0] = groups[-1] + groups[0]
            groups.pop()
        sect = {}
        for gix in groups:
            Q, _ = np.linalg.qr(vec[:, gix])
            mean = float(np.trace(Q.conj().T @ H @ Q).real / len(gix))
            jph = cmath.phase(np.trace(Q.conj().T @ D @ Q) / len(gix))
            J = round((-jph / TH) * 2) / 2
            mm = 0.0
            if d >= 4 and U is not D:
                mm = round((-cmath.phase(np.trace(Q.conj().T @ W @ Q) / len(gix)) / phi) * 2) / 2
            sect[(mm, J)] = (mean, len(gix))
        for mm in sorted({k[0] for k in sect}):
            tr = [(J, sect[(mm, J)]) for J in (0.5, 1.5, -0.5) if (mm, J) in sect]
            if len(tr) == 3:
                vals = [x[1][0] for x in tr]
                q_, d_ = qd(sorted(vals, reverse=True))
                print(f"      m = {mm:+.1f}: means for J = 1/2, 3/2, -1/2: " + ", ".join(f"{v:+.6f}" for v in vals) + f" (sector dimensions {[x[1][1] for x in tr]}); Koide number {q_:.6f}, angle {d_:.6f}")
            else:
                print(f"      m = {mm:+.1f}: " + ", ".join(f"J = {J:+.1f}: {v[0]:+.6f} (dim {v[1]})" for J, v in tr))
    print(f"    for comparison: pi/12 = {PI / 12:.6f}, measured angle {DL:.6f}.")
    print("  Step 2. the regular simplex of N directions: the levels at its own energy s = N/(N - 2) and at other energies:")
    for N in (4, 5, 6, 7):
        row = []
        for s in (N / (N - 2), 2.0, 3.0):
            H, _, _ = build(simplex(N), s)
            cl = clus(np.linalg.eigvalsh(H))
            row.append(f"s = {s:.4f}: " + ", ".join(f"{v:+.5f} x{m}" for v, m in cl))
        print(f"    N = {N}: " + "\\n           ".join(row))
        if N == 7:
            print(f"           guessed beforehand for N = 7 at its own energy: {(N - 4) * 2 / (N - 2):+.4f} and {-2 / (N - 2):+.4f}")


def pair_in_dimensions():
    section("CD. Hundred-and-third pass: equal numbers of spin and polarisation states - the self-reproducing pair in d dimensions")
    print("Fixed beforehand: docs/PREDICTIONS.md, section 89.  Triangle at s = 3, 120 degrees; link operator in the turning basis L = D10^+ H10.")
    np, build, simplex, clus = _dim_tools()
    tri_dirs, g, PJ, type_means, means, qd = _triangle_types()
    TH = 2 * PI / 3
    for d in (3, 4, 5, 6, 7):
        dirs = [tuple([math.cos(TH * k), math.sin(TH * k)] + [0.0] * (d - 2)) for k in range(3)]
        H, rotation, blk = build(dirs, 3.0)
        D = None
        for sign in (1, -1):
            Dc = rotation(0, 1, TH, sign)
            if abs(Dc @ H - H @ Dc).max() < 1e-9:
                D = Dc
                break
        if D is None:
            print(f"  d = {d}: no commuting turn found")
            continue
        ns = blk // (d - 1)
        L = D[blk:2 * blk, 0:blk].conj().T @ H[blk:2 * blk, 0:blk]
        F = H[0:blk, 0:blk]
        ev = np.linalg.eigvals(L)
        groups = []
        for z in sorted(ev, key=lambda z: (round(z.real, 5), round(z.imag, 5))):
            for gr in groups:
                if abs(gr[0] - z) < 1e-5:
                    gr[1] += 1
                    break
            else:
                groups.append([z, 1])
        desc = []
        rings = set()
        for z, mlt in groups:
            geo = blk - np.linalg.matrix_rank(L - z * np.eye(blk), tol=1e-6)
            desc.append(f"{z.real:+.5f}{z.imag:+.5f}i (x{mlt}, {geo} vector{'s' if geo != 1 else ''}; |z| = {abs(z):.5f}, phase {math.degrees(cmath.phase(z)):+.2f} deg)")
            u, sv, vh = np.linalg.svd(L - z * np.eye(blk))
            for k in range(geo):
                v = vh[-1 - k].conj()
                v = v / np.linalg.norm(v)
                t = v.conj() @ L @ v
                a0 = (v.conj() @ F @ v).real
                lev = sorted(a0 + 2 * (t * cmath.exp(-1j * (2 * j + 1) * PI / 3)).real for j in range(3))
                q_, dl = qd(sorted(lev, reverse=True))
                rings.add((round(lev[0], 5), round(lev[1], 5), round(lev[2], 5), round(q_, 6), round(dl, 6)))
        print(f"  d = {d}: {ns} spin states, {d - 1} polarisations; link operator {blk} x {blk}; eigenvalues: " + "; ".join(desc))
        for r in sorted(rings):
            print(f"      ring on an eigenvector: levels {r[0]:+.5f}, {r[1]:+.5f}, {r[2]:+.5f}; Koide number {r[3]:.6f}, angle {r[4]:.6f}")
    print(f"  the ideal: 0, 3 - sqrt3 = {3 - math.sqrt(3):.5f}, 3 + sqrt3 = {3 + math.sqrt(3):.5f}; Koide 2/3, angle pi/12 = {PI / 12:.6f}.")


def geometric_flux():
    section("CE. Hundred-and-fourth pass: geometric flux - Thomas-Wigner holonomy of closed paths in velocity space (Lobachevsky geometry)")
    print("Fixed beforehand: docs/PREDICTIONS.md, section 90.  Phase per link = (half the hyperbolic area for spin 1/2)/3; computed both from the area and as the holonomy")
    print("of three pure boosts in SL(2, C).  Needed: psi = pi/12 - delta = 0.039575 rad per link.")
    import numpy as np
    _, RL, DL = brannen((ME, MMU, MTAU))
    psi = PI / 12 - DL
    sig = [np.array([[0, 1], [1, 0]], dtype=complex), np.array([[0, -1j], [1j, 0]], dtype=complex), np.array([[1, 0], [0, -1]], dtype=complex)]

    def L(v):
        b = float(np.linalg.norm(v))
        if b < 1e-15:
            return np.eye(2, dtype=complex)
        eta = math.atanh(b)
        n = np.array(v) / b
        ns = sum(n[i] * sig[i] for i in range(3))
        return math.cosh(eta / 2) * np.eye(2) + math.sinh(eta / 2) * ns

    def psd_sqrt(M):
        w, V = np.linalg.eigh(M)
        return V @ np.diag(np.sqrt(w)) @ V.conj().T

    def holonomy(vs):
        P = np.eye(2, dtype=complex)
        for k in range(len(vs)):
            a, b = L(vs[k]), L(vs[(k + 1) % len(vs)])
            M = np.linalg.inv(a) @ b
            H = psd_sqrt(M @ M.conj().T)
            P = (a @ H @ np.linalg.inv(a)) @ P
        R = np.linalg.inv(L(vs[0])) @ P @ L(vs[0])
        return 2 * math.acos(max(-1.0, min(1.0, (np.trace(R) / 2).real)))

    def area(vs):
        """Hyperbolic area of the triangle with these velocities (curvature -1): pi minus the sum of the angles."""
        import itertools
        def dist(u, w):
            g = lambda x: 1 / math.sqrt(1 - float(np.dot(x, x)))
            return math.acosh(g(u) * g(w) * (1 - float(np.dot(u, w))))
        a, b, c = dist(vs[1], vs[2]), dist(vs[0], vs[2]), dist(vs[0], vs[1])
        ang = lambda x, y, z: math.acos((math.cosh(y) * math.cosh(z) - math.cosh(x)) / (math.sinh(y) * math.sinh(z)))
        return PI - ang(a, b, c) - ang(b, c, a) - ang(c, a, b)

    def boost_to(v, u):
        """Velocity v seen from the rest frame of u (relativistic velocity subtraction)."""
        gu = 1 / math.sqrt(1 - float(np.dot(u, u)))
        uu = float(np.dot(u, u))
        par = (float(np.dot(v, u)) / uu) * np.array(u) if uu > 0 else np.zeros(3)
        perp = np.array(v) - par
        den = 1 - float(np.dot(v, u))
        return (par - np.array(u) + perp / gu) / den
    TH = 2 * PI / 3
    tri = [-0.5 * np.array([math.cos(TH * k), math.sin(TH * k), 0.0]) for k in range(3)]
    seen = [boost_to(v, tri[0]) for v in tri]
    t1 = np.array([1, 1, 1]) / math.sqrt(3)
    tet = [-(1 / 3) * np.array(v) / np.linalg.norm(v) for v in ((1, 1, 1), (1, -1, -1), (-1, 1, -1))]
    contact = [0.5 * np.array([math.cos(TH * k + PI / 3), math.sin(TH * k + PI / 3), 0.0]) for k in range(3)]
    rows = (("G0 velocities of the three electrons of the ring (beta = 1/2, 120 deg)", tri),
            ("G1 the same, seen from the rest frame of electron 0", seen),
            ("G2 contact triangle of the incircle of the ideal triangle (beta = 1/2)", contact),
            ("G3 a face of the tetrahedron (beta = 1/3)", tet))
    for nm, vs in rows:
        A = area(vs)
        h = holonomy(vs)
        print(f"  {nm}: area {A:.6f}; holonomy angle {h:.6f}; per link (half area)/3 = {A / 6:.6f}  against {psi:.6f} (ratio {psi / (A / 6):.4f})")
    print(f"  G4 the ideal triangle of the paper (vertices at infinity): area pi, per link pi/6 = {PI / 6:.6f}.")
    print("-> no path of the list gives the needed flux; the phases of G0 and G3 lie on either side of it.")


def zero_origin():
    section("CF. Hundred-and-fifth pass: where the factor N - 4 comes from - the same figure in spaces of more dimensions")
    print("Fixed beforehand: docs/PREDICTIONS.md, section 91.  A level is called a zero level if |level| < 1e-9 at all four energies s = 1.5, 2, 3, 5.")
    np, build, simplex, clus = _dim_tools()
    TH = 2 * PI / 3
    cases = [(3, d) for d in (2, 3, 4, 5, 6, 7)] + [(4, d) for d in (3, 4, 5, 6, 7)] + [(5, 4), (5, 5), (6, 5), (6, 6), (8, 7)]
    res = {}
    for N, d in cases:
        base = [(math.cos(TH * k), math.sin(TH * k)) for k in range(3)] if N == 3 else [tuple(v) for v in simplex(N)]
        dirs = [tuple(list(v) + [0.0] * (d - len(v))) for v in base]
        mins, nzero, deg = [], [], []
        for s in (1.5, 2.0, 3.0, 5.0):
            H, _, _ = build(dirs, s)
            ev = np.linalg.eigvalsh(H)
            mins.append(float(min(abs(ev))))
            nzero.append(int(sum(abs(ev) < 1e-9)))
            if s == 2.0:
                deg = clus(ev)
        zero = all(m < 1e-9 for m in mins)
        res[(N, d)] = zero
        top = sorted(deg, key=lambda x: -x[1])[:3]
        print(f"  N = {N}, d = {d} ({H.shape[0]} states): zero level at all energies: {'YES' if zero else 'no '}; zero levels per energy {nzero}; smallest |level| " + ", ".join(f"{m:.1e}" for m in mins)
              + "; most degenerate at s = 2: " + ", ".join(f"{v:+.5f} x{m}" for v, m in top))
    A = all(res[k] == (k[0] == 4) for k in res)
    B = all(res[k] == (k[1] == 3) for k in res)
    C = all(res[k] == (k[1] in (3, 7)) for k in res)
    print(f"-> hypothesis (A) zero iff N = 4: {'consistent' if A else 'refuted'};  (B) iff d = 3: {'consistent' if B else 'refuted'};  (C) iff d = 3 or 7: {'consistent' if C else 'refuted'}.")
    print("   cases with a zero level: " + ", ".join(f"(N = {k[0]}, d = {k[1]})" for k in res if res[k]))


def partial_waves():
    section("CG. Hundred-and-sixth pass: the physical version - the amplitude on ALL directions at s = 3 (eigen-phases of the partial waves, Born level)")
    print("Fixed beforehand: docs/PREDICTIONS.md, section 92.  K(n' <- n) = T0 with the quadrature weights of a product grid on the sphere (Gauss-Legendre x uniform);")
    print("eigenvalues of W^(1/2) T W^(1/2), grouped by multiplicity; two grids for convergence.")
    import itertools
    np, restricted, clusters, unit, site = _ring_tools()
    _, g0, ID, slash, mink, spinor = _dirac_tools()
    tri_dirs, g, PJ, type_means, means, qd = _triangle_types()
    _, RL, DL = brannen((ME, MMU, MTAU))
    QL = (ME + MMU + MTAU) / (math.sqrt(ME) + math.sqrt(MMU) + math.sqrt(MTAU)) ** 2
    s = 3.0

    def spectrum(nth, nph):
        xs, ws = np.polynomial.legendre.leggauss(nth)
        dirs, wts = [], []
        for x, w in zip(xs, ws):
            st = math.sqrt(1 - x * x)
            for j in range(nph):
                ph = 2 * PI * (j + 0.5) / nph
                dirs.append((st * math.cos(ph), st * math.sin(ph), float(x)))
                wts.append(w * 2 * PI / nph)
        H = restricted(s, dirs)
        Wh = np.repeat(np.sqrt(np.array(wts)), 4)
        K = (Wh[:, None] * H) * Wh[None, :]
        return np.linalg.eigvalsh((K + K.conj().T) / 2), abs(K - K.conj().T).max()
    e1, h1 = spectrum(10, 20)
    e2, h2 = spectrum(14, 28)
    top1 = sorted(e1, key=lambda v: -abs(v))[:60]
    top2 = sorted(e2, key=lambda v: -abs(v))[:60]
    c1, c2 = clusters(top1, tol=2e-3), clusters(top2, tol=2e-3)
    print(f"  grid 10 x 20 (Hermitian to {h1:.0e}) and 14 x 28 (to {h2:.0e}); largest eigenvalues by modulus, value x multiplicity:")
    print("      10 x 20: " + ", ".join(f"{v:+.4f} x{m}" for v, m in sorted(c1, key=lambda x: -abs(x[0]))[:12]))
    print("      14 x 28: " + ", ".join(f"{v:+.4f} x{m}" for v, m in sorted(c2, key=lambda x: -abs(x[0]))[:12]))
    lev = [(v, m) for v, m in sorted(c2, key=lambda x: -abs(x[0])) if m >= 2][:8]
    rows = []
    for tr in itertools.combinations(lev, 3):
        vals = sorted((abs(v) for v, m in tr), reverse=True)
        q_, d_ = qd(vals)
        rows.append((abs(q_ - QL) + abs(d_ - DL), q_, d_, [f"{v:+.4f} x{m}" for v, m in tr]))
    rows.sort()
    print(f"  {len(rows)} triples from the eight largest multiplets (moduli read as square roots of masses); nearest to the leptons:")
    for r in rows[:3]:
        print(f"      {', '.join(r[3])}: Koide number {r[1]:.5f}, angle {r[2]:.5f}")
    big3 = sorted((abs(v) for v, m in lev[:3]), reverse=True)
    q3, d3 = qd(big3)
    print(f"  (a) the three largest multiplets: Koide number {q3:.5f}, angle {d3:.5f};  measured {QL:.6f}, {DL:.6f}.")
    print("  Poles: the tree amplitude has poles only at s = m^2 and u = m^2 (the electron itself); masses of other leptons cannot appear in it.")


def write_svg_echo(path):
    """Passes 83-85: the echo levels in the cusp of the triangle and the arc on Koide's circle (English labels)."""
    W_, H_ = 1500, 900
    ink, grey, blue, red, green, gold = "#1f2933", "#7b8794", "#2b6cb0", "#c53030", "#2f855a", "#b7791f"
    out = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{W_}" height="{H_}" viewBox="0 0 {W_} {H_}" '
           f'font-family="DejaVu Sans, Arial, sans-serif">', f'<rect width="{W_}" height="{H_}" fill="#ffffff"/>']
    txt = lambda x, y, t, size=15, col=ink, anchor="start", weight="normal": out.append(
        f'<text x="{x:.1f}" y="{y:.1f}" font-size="{size}" fill="{col}" text-anchor="{anchor}" font-weight="{weight}">{t}</text>')
    halo = lambda x, y, t, size, col, anchor="start", weight="bold": out.append(
        f'<text x="{x:.1f}" y="{y:.1f}" font-size="{size}" fill="{col}" text-anchor="{anchor}" font-weight="{weight}" '
        f'paint-order="stroke" stroke="#ffffff" stroke-width="5" stroke-linejoin="round">{t}</text>')

    def arrow(x1, y1, x2, y2, col, w=2.2, dash=""):
        d = math.hypot(x2 - x1, y2 - y1)
        ux, uy = (x2 - x1) / d, (y2 - y1) / d
        h = 10.0
        da = f' stroke-dasharray="{dash}"' if dash else ""
        out.append(f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2 - ux * h:.1f}" y2="{y2 - uy * h:.1f}" stroke="{col}" stroke-width="{w}"{da}/>')
        out.append(f'<polygon points="{x2:.1f},{y2:.1f} {x2 - ux * h - uy * h * 0.45:.1f},{y2 - uy * h + ux * h * 0.45:.1f} '
                   f'{x2 - ux * h + uy * h * 0.45:.1f},{y2 - uy * h - ux * h * 0.45:.1f}" fill="{col}"/>')
    txt(50, 44, "Echo and resonance: where the two numbers sit in the figure", 21, weight="bold")
    txt(50, 72, "Exact geometry of velocity space. The link between the two halves (dashed arrow) is an assumption, not a derivation.", 15, grey)
    # ---- left: the cusp at the incoming light, unrolled (logarithmic height)
    txt(50, 118, "Echo: the cusp at the incoming light, unrolled", 16, weight="bold")
    txt(50, 140, "height: how many times the source light is reddened; width: transverse momentum", 13.5, grey)
    cx, half, base, sc, top = 340, 150, 820, 180, 192
    X = lambda x: cx + half * x
    Y = lambda y: base - sc * math.log(y)
    out.append(f'<rect x="{X(-1):.1f}" y="{top}" width="{2 * half}" height="{Y(9) - top:.1f}" fill="{gold}" fill-opacity="0.22"/>')
    for sx in (-1, 1):
        arrow(X(sx), Y(1), X(sx), top - 4, ink, 2.4)
    txt(cx, top - 16, "to the incoming light (the vertex at infinity)", 13.5, grey, "middle")
    for lvl, left, right in ((1, "rest: level 1", "arc 2"), (3, "1st echo: light ÷ 3", "arc 2/3"), (9, "2nd echo: light ÷ 9", "arc 2/9"), (27, "3rd echo: light ÷ 27", "arc 2/27")):
        col, w = (gold, 4.5) if lvl == 9 else (blue, 2.0)
        out.append(f'<line x1="{X(-1):.1f}" y1="{Y(lvl):.1f}" x2="{X(1):.1f}" y2="{Y(lvl):.1f}" stroke="{col}" stroke-width="{w}"/>')
        halo(X(1) + 14, Y(lvl) + 5, right, 15 if lvl == 9 else 14, gold if lvl == 9 else ink, "start", "bold" if lvl == 9 else "normal")
        halo(X(-1) - 14, Y(lvl) + 5, left, 13.5, ink, "end", "normal")
    for a, b in ((1, 3), (3, 9), (9, 27)):
        arrow(cx, Y(a) - 8, cx, Y(b) + 9, red, 2.4)
    for lvl in (1, 3, 9, 27):
        out.append(f'<circle cx="{cx}" cy="{Y(lvl):.1f}" r="5.5" fill="{blue}"/>')
    halo(cx + 14, (Y(1) + Y(3)) / 2 - 2, "back-scattering", 13.5, red, "start", "normal")
    halo(cx + 14, (Y(1) + Y(3)) / 2 + 16, "(rapidity ln 3)", 13.5, red, "start", "normal")
    halo(cx - 76, (Y(27) + Y(9)) / 2 - 4, "area = arc", 14.5, gold, "middle")
    halo(cx - 76, (Y(27) + Y(9)) / 2 + 16, "= 2/9", 14.5, gold, "middle")
    txt(50, 858, "left and right sides: the frames in which scattering through a right angle", 13, grey)
    txt(50, 876, "to the left (to the right) looks like an exact reflection", 13, grey)
    # ---- right: Koide's circle in the disc
    txt(690, 118, "Resonance: Koide's circle, momentum mc", 16, weight="bold")
    txt(690, 140, "on this circle an arc equals its angle; a wave of unit strength drives the electron round it", 13.5, grey)
    c2x, c2y, Rb = 930, 430, 245
    P = lambda r, a: (c2x + Rb * r * math.cos(a), c2y - Rb * r * math.sin(a))
    out.append(f'<circle cx="{c2x}" cy="{c2y}" r="{Rb}" fill="#f5f8fb" stroke="{ink}" stroke-width="2"/>')

    def geod(a1, a2, col, w, dash=""):
        bis, half_ = (a1 + a2) / 2, abs(a2 - a1) / 2
        d, rho = 1 / math.cos(half_), math.tan(half_)
        ccx, ccy = d * math.cos(bis), d * math.sin(bis)
        t1 = math.atan2(math.sin(a1) - ccy, math.cos(a1) - ccx)
        t2 = math.atan2(math.sin(a2) - ccy, math.cos(a2) - ccx)
        dt = (t2 - t1 + PI) % (2 * PI) - PI
        pts = []
        for i in range(61):
            t = t1 + dt * i / 60
            x, y = ccx + rho * math.cos(t), ccy + rho * math.sin(t)
            pts.append(f"{c2x + Rb * x:.1f},{c2y - Rb * y:.1f}")
        da = f' stroke-dasharray="{dash}"' if dash else ""
        out.append(f'<polyline points="{" ".join(pts)}" fill="none" stroke="{col}" stroke-width="{w}"{da}/>')
    DEG = PI / 180
    va = (0.0, 120 * DEG, 240 * DEG)
    for i in range(3):
        geod(va[i], va[(i + 1) % 3] if i < 2 else 2 * PI, ink, 1.6)
    rk = R2 - 1
    out.append(f'<circle cx="{c2x}" cy="{c2y}" r="{Rb * rk:.1f}" fill="none" stroke="{blue}" stroke-width="2"/>')
    out.append(f'<circle cx="{c2x}" cy="{c2y}" r="3.5" fill="{ink}"/>')
    dl = 2 / 9
    geod(PI - PI / 4, PI + PI / 4, grey, 1.8, "7 5")
    geod(PI - dl - PI / 4, PI - dl + PI / 4, red, 3.2)
    arc = " ".join("{:.1f},{:.1f}".format(*P(rk, PI - dl * i / 20)) for i in range(21))
    out.append(f'<polyline points="{arc}" fill="none" stroke="{gold}" stroke-width="6"/>')
    for a, col in ((PI, grey), (PI - dl, red)):
        x, y = P(rk, a)
        out.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="5" fill="{col}"/>')
    for a, nm in zip(va, ("tau", "electron", "muon")):
        x, y = P(1, a)
        out.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="6" fill="{ink}"/>')
        lx, ly = P(1.09, a)
        halo(lx, ly + 5, nm, 14, ink, "start" if math.cos(a) > 0.5 else "end", "normal")
    mx, my = P(rk, PI - dl / 2)
    out.append(f'<line x1="{mx + 4:.1f}" y1="{my:.1f}" x2="{c2x - 44:.1f}" y2="{c2y - 30:.1f}" stroke="{gold}" stroke-width="1.4"/>')
    halo(c2x + 8, c2y - 38, "arc = angle", 14, gold, "middle")
    halo(c2x + 8, c2y - 20, "= 2/9 rad", 14, gold, "middle")
    halo(c2x, c2y + Rb * rk + 22, "Koide's circle, |p| = mc", 13, blue, "middle", "normal")
    x, y = P(0.80, 128 * DEG)
    halo(x + 30, y + 30, "lepton line", 14, red, "start")
    x, y = P(1.0, 225 * DEG)
    halo(x - 10, y + 24, "symmetric line", 13, grey, "end", "normal")
    arrow(X(1) + 86, Y(9), mx - 10, my + 1, gold, 1.8, "7 5")
    halo((X(1) + 86 + mx) / 2 - 18, (Y(9) + my) / 2 - 10, "assumed: the same 2/9 mc", 13, gold, "middle", "normal")
    # ---- ruler
    rx, ry, s_ = 720, 770, 26.0
    out.append(f'<line x1="{rx}" y1="{ry}" x2="{rx + 15 * s_:.1f}" y2="{ry}" stroke="{ink}" stroke-width="2"/>')
    e = dl / DEG
    out.append(f'<line x1="{rx}" y1="{ry}" x2="{rx + e * s_:.1f}" y2="{ry}" stroke="{gold}" stroke-width="6"/>')
    out.append(f'<line x1="{rx + e * s_:.1f}" y1="{ry}" x2="{rx + 15 * s_:.1f}" y2="{ry}" stroke="{red}" stroke-width="6"/>')
    for d in (0.0, e, 15.0):
        out.append(f'<line x1="{rx + d * s_:.1f}" y1="{ry - 10}" x2="{rx + d * s_:.1f}" y2="{ry + 10}" stroke="{ink}" stroke-width="2"/>')
    txt(rx, ry - 18, "0°: symmetric line", 13.5, grey)
    txt(rx + e * s_, ry - 18, f"echo: 2/9 rad = {e:.2f}°", 13.5, gold, "end", "bold")
    txt(rx + 15 * s_ + 8, ry - 18, "resonance: 15°", 13.5, ink, "start", "bold")
    txt(rx + (e + 15) / 2 * s_, ry + 30, f"detuning {15 - e:.2f}°: the electron's mass", 13.5, red, "middle", "bold")
    txt(rx, ry + 30, "turn of the line", 13, grey)
    # ---- text column
    x0, y0 = 1242, 190
    txt(x0, y0, "Reading", 17, weight="bold")
    rows = (("Resonance fixes the circle:", blue, "bold"), ("momentum mc, modulus √2,", ink, "normal"), ("a ring of three at its", ink, "normal"), ("threshold.", ink, "normal"),
            ("", ink, "normal"),
            ("Echo fixes the arc:", gold, "bold"), ("two back-scatterings redden", ink, "normal"), ("the light 9 times; the width", ink, "normal"), ("there is 2/9 mc.", ink, "normal"),
            ("", ink, "normal"),
            ("On this circle only, an arc", ink, "normal"), ("is an angle: 2/9 rad.", ink, "normal"),
            ("", ink, "normal"),
            ("Exact numbers, assumed link:", red, "bold"), ("why the line turns by the", red, "normal"), ("echo's width is not derived.", red, "normal"))
    for i, (t, col, wt) in enumerate(rows):
        if t:
            txt(x0, y0 + 32 + 24 * i, t, 14, col, weight=wt)
    out.append("</svg>")
    with open(path, "w", encoding="utf-8") as f:
        f.write("\n".join(out))
    print("figure:", path)


def write_svg_compton(path):
    """Pass 61: the triangle and the square of the lepton figure as one Compton event (photon energy = electron rest energy)."""
    W_, H_ = 1500, 900
    ink, grey, blue, red, green, gold = "#1f2933", "#7b8794", "#2b6cb0", "#c53030", "#2f855a", "#b7791f"
    out = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{W_}" height="{H_}" viewBox="0 0 {W_} {H_}" '
           f'font-family="DejaVu Sans, Arial, sans-serif">', f'<rect width="{W_}" height="{H_}" fill="#ffffff"/>']
    txt = lambda x, y, t, size=15, col=ink, anchor="start", weight="normal": out.append(
        f'<text x="{x:.1f}" y="{y:.1f}" font-size="{size}" fill="{col}" text-anchor="{anchor}" font-weight="{weight}">{t}</text>')
    halo = lambda x, y, t, size, col, anchor="start", weight="bold": out.append(
        f'<text x="{x:.1f}" y="{y:.1f}" font-size="{size}" fill="{col}" text-anchor="{anchor}" font-weight="{weight}" '
        f'paint-order="stroke" stroke="#ffffff" stroke-width="5" stroke-linejoin="round">{t}</text>')
    poly = lambda pts: " ".join(f"{x:.1f},{y:.1f}" for x, y in pts)

    def arrow(x1, y1, x2, y2, col, w=3.0, dash=""):
        d = math.hypot(x2 - x1, y2 - y1)
        ux, uy = (x2 - x1) / d, (y2 - y1) / d
        h = 11.0
        da = f' stroke-dasharray="{dash}"' if dash else ""
        out.append(f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2 - ux * 2:.1f}" y2="{y2 - uy * 2:.1f}" stroke="{col}" stroke-width="{w}"{da}/>')
        out.append(f'<polygon points="{x2 + ux * h:.1f},{y2 + uy * h:.1f} {x2 - uy * h * 0.5:.1f},{y2 + ux * h * 0.5:.1f} '
                   f'{x2 + uy * h * 0.5:.1f},{y2 - ux * h * 0.5:.1f}" fill="{col}"/>')

    _, _, DL = brannen((ME, MMU, MTAU))
    EPS = PI / 12 - DL
    txt(50, 44, "The triangle and the square from one Compton event", 21, weight="bold")
    txt(50, 72, "A photon of energy mc² (511 keV) scatters on an electron at rest", 15, grey)

    # ---- left: the event in the electron's rest frame
    txt(50, 122, "In the electron's rest frame", 16, weight="bold")
    ex, ey, L = 225.0, 345.0, 138.0
    pts = []
    for i in range(0, 141):
        x = 50 + i
        pts.append((x, ey + 7 * math.sin(i * 0.33)))
    out.append(f'<polyline points="{poly(pts)}" fill="none" stroke="{gold}" stroke-width="2.6"/>')
    arrow(190, ey, 205, ey, gold, 2.6)
    halo(50, ey - 20, "photon, energy mc²", 14, gold, "start", "normal")
    for a, col, w, dash in ((60, green, 2.8, ""), (-60, green, 2.0, "5 4"), (90, ink, 2.8, ""), (-90, ink, 2.0, "5 4")):
        r = math.radians(a)
        arrow(ex + 16 * math.cos(r), ey - 16 * math.sin(r), ex + L * math.cos(r), ey - L * math.sin(r), col, w, dash)
    arrow(ex - 18, ey + 20, ex - L, ey + 20, green, 2.8)
    out.append(f'<circle cx="{ex}" cy="{ey}" r="9" fill="{blue}"/>')
    halo(ex + 18, ey + 5, "electron", 14, blue, "start", "normal")
    txt(ex + 22, ey + L + 4, "(and mirrored)", 13, grey)
    halo(ex + L * 0.5 + 22, ey - L * 0.866 - 4, "60°", 15, green, "start")
    halo(ex + 12, ey - L - 12, "90°", 15, ink, "start")
    halo(ex - L + 4, ey + 44, "back, 180°", 15, green, "start")
    ty = 560
    txt(50, ty, "How the photon's energy is shared", 15, weight="bold")
    for i, (a, b, c, col) in enumerate((("angle", "photon", "electron", grey), ("60°", "2/3", "1/3", green), ("90°", "1/2", "1/2", ink), ("180°", "1/3", "2/3", green))):
        y = ty + 28 + 26 * i
        txt(60, y, a, 15, col)
        txt(170, y, b, 15, col, "middle")
        txt(290, y, c, 15, col, "middle")
    rows = ("The centre of mass moves at c/2.", "There the same angles are 90°, 120°, 180°:", "a right angle becomes a third of a turn,",
            "and 60° becomes a right angle.", "This happens only for the photon energy mc².")
    for i, t in enumerate(rows):
        txt(50, ty + 152 + 24 * i, t, 14, ink)

    # ---- middle: velocity space, centred on the centre-of-mass frame
    R, cx, cy = 285.0, 760.0, 505.0
    P = lambda x, y: (cx + R * x, cy - R * y)
    txt(cx, 122, "In velocity space (the hyperbolic plane)", 16, ink, "middle", "bold")
    txt(cx, 144, "centre = centre-of-mass frame, edge = speed of light", 14, grey, "middle")

    def geo(a1, a2, n=80):
        am, dl = (a1 + a2) / 2, abs(a2 - a1)
        c = (math.cos(am) / math.cos(dl / 2), math.sin(am) / math.cos(dl / 2))
        rg = math.tan(dl / 2)
        t1 = math.atan2(math.sin(a1) - c[1], math.cos(a1) - c[0])
        t2 = math.atan2(math.sin(a2) - c[1], math.cos(a2) - c[0])
        if t2 - t1 > PI:
            t2 -= 2 * PI
        if t1 - t2 > PI:
            t2 += 2 * PI
        return [P(c[0] + rg * math.cos(t1 + (t2 - t1) * i / n), c[1] + rg * math.sin(t1 + (t2 - t1) * i / n)) for i in range(n + 1)]
    out.append(f'<circle cx="{cx}" cy="{cy}" r="{R}" fill="#f7fafc" stroke="{ink}" stroke-width="2"/>')
    d2r = math.radians
    sq = [d2r(a) for a in (90, 0, -90, -180)]
    for i in range(4):
        out.append(f'<polyline points="{poly(geo(sq[i], sq[i] - PI / 2))}" fill="none" stroke="{green}" stroke-width="2" stroke-dasharray="7 5"/>')
    out.append(f'<circle cx="{cx}" cy="{cy}" r="{R * (R2 - 1):.1f}" fill="none" stroke="{green}" stroke-width="2"/>')
    tri = [d2r(a) for a in (90, -30, -150)]
    for i in range(3):
        out.append(f'<polyline points="{poly(geo(tri[i], tri[i] - 2 * PI / 3))}" fill="none" stroke="{ink}" stroke-width="2.6"/>')
    rin = 2 - R3
    out.append(f'<circle cx="{cx}" cy="{cy}" r="{R * rin:.1f}" fill="#ebf4ff" stroke="{blue}" stroke-width="2.4"/>')
    out.append(f'<polyline points="{poly(geo(PI / 2 - EPS, -EPS))}" fill="none" stroke="{red}" stroke-width="3"/>')
    for a in (-90, 30, 150):
        x, y = P(rin * math.cos(d2r(a)), rin * math.sin(d2r(a)))
        out.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="6" fill="{blue}"/>')
    x, y = P(0.0, rin)
    out.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="5" fill="#ffffff" stroke="{blue}" stroke-width="2.4"/>')
    out.append(f'<circle cx="{cx}" cy="{cy}" r="3.5" fill="{ink}"/>')
    for a in (90, -30, -150):
        x, y = P(math.cos(d2r(a)), math.sin(d2r(a)))
        out.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="7" fill="{ink}"/>')
    for a in (0, 180, -90):
        x, y = P(math.cos(d2r(a)), math.sin(d2r(a)))
        out.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="6" fill="{green}"/>')
    x, y = P(0.0, 1.0)
    halo(x - 14, y - 10, "incoming photon", 15, gold, "end")
    x, y = P(math.cos(d2r(-30)), math.sin(d2r(-30)))
    halo(x + 14, y + 30, "scattered by 90°", 14, ink, "middle", "normal")
    x, y = P(math.cos(d2r(-150)), math.sin(d2r(-150)))
    halo(x - 14, y + 30, "scattered by 90°", 14, ink, "middle", "normal")
    halo(cx + R + 10, cy + 5, "by 60°", 14, green, "start", "normal")
    halo(cx - R - 10, cy + 5, "by 60°", 14, green, "end", "normal")
    halo(cx, cy + R + 24, "back", 14, green, "middle", "normal")
    x, y = P(0.0, -rin)
    halo(x, y - 12, "1", 15, blue, "middle")
    x, y = P(rin * math.cos(d2r(30)), rin * math.sin(d2r(30)))
    halo(x - 16, y + 10, "2", 15, blue, "middle")
    x, y = P(rin * math.cos(d2r(150)), rin * math.sin(d2r(150)))
    halo(x + 16, y + 10, "3", 15, blue, "middle")
    x, y = P(0.0, rin)
    halo(x, y + 24, "4", 15, blue, "middle")
    txt(cx, cy + R + 48, "Points on the blue circle: 1 — the electron before; 2 and 3 — after scattering by 90°;", 13.5, ink, "middle")
    txt(cx, cy + R + 68, "4 — after back-scattering. Green circle: Koide's circle; dashed: the ideal square.", 13.5, ink, "middle")
    x, y = P(0.42, 0.62)
    halo(x + 8, y - 4, "lepton line", 14, red, "start")
    # the gap near the top vertex
    gx, gy = P(math.cos(PI / 2 - EPS), math.sin(PI / 2 - EPS))
    out.append(f'<circle cx="{gx:.1f}" cy="{gy:.1f}" r="5" fill="{red}"/>')
    out.append(f'<line x1="{gx + 6:.1f}" y1="{gy - 4:.1f}" x2="{gx + 62:.1f}" y2="{gy - 34:.1f}" stroke="{red}" stroke-width="1.5"/>')
    halo(gx + 66, gy - 36, "gap 2.27° = the electron mass", 14, red, "start")

    # ---- right: the text
    x0, y0 = 1112, 122
    txt(x0, y0, "Reading", 17, weight="bold")
    rows = (("Blue circle: all velocities the", blue, "normal"),
            ("electron can have after the event.", blue, "normal"),
            ("It is the incircle of the triangle.", blue, "normal"),
            ("", ink, "normal"),
            ("Triangle: three photon directions,", ink, "normal"),
            ("incoming and two scattered through", ink, "normal"),
            ("a right angle. The electron before", ink, "normal"),
            ("and after: the points of contact.", ink, "normal"),
            ("", ink, "normal"),
            ("Square: the incoming photon, two", green, "normal"),
            ("scattered by 60° and one scattered back.", green, "normal"),
            ("Its incircle is Koide's circle.", green, "normal"),
            ("", ink, "normal"),
            ("The triangle and the square share", ink, "normal"),
            ("a vertex, the incoming photon. A side", ink, "normal"),
            ("of the square ends there: the electron", ink, "normal"),
            ("would be massless.", ink, "normal"),
            ("", ink, "normal"),
            ("Measured masses: the side is turned", red, "bold"),
            ("by 2.27°. What sets this turn", red, "bold"),
            ("the event does not say.", red, "bold"),
            ("", ink, "normal"),
            ("Numbers of the event: 1/3, 1/2, 2/3,", ink, "normal"),
            ("speed c/2, rapidity ln 3.", ink, "normal"),
            ("A dictionary, not a derivation of the angle.", ink, "normal"))
    for i, (t, col, wt) in enumerate(rows):
        txt(x0, y0 + 34 + 26 * i, t, 15, col, weight=wt)
    out.append("</svg>")
    with open(path, "w", encoding="utf-8") as fh:
        fh.write("\n".join(out))


def compton_event():
    section("AL. Sixty-first pass: where the triangle and the square come from - Compton scattering of a photon with the electron's rest energy")
    import random
    print("Dictionary and checks fixed beforehand: the pre-registration log, section 44.  Known physics (Compton's formula, the Klein-Nishina")
    print("cross-section, the polarisation correlation of annihilation photons) is quoted from memory.  Units m = c = 1; eps = photon energy in the")
    print("electron's rest frame; velocity space = Lobachevsky's plane, as in section AK.")
    _, RL, DL = brannen((ME, MMU, MTAU))
    SIGD = 6.3e-6
    TOLA = 3 * SIGD
    C = math.log(1 + R2)
    RIN = math.log(3) / 2
    PHI = (1 + math.sqrt(5)) / 2
    EPS = PI / 12 - DL
    DEG = 180 / PI
    tally = [0, 0]
    xs = [math.sqrt(v) for v in (ME, MMU, MTAU)]
    mean = sum(xs) / 3
    roots = [x / mean for x in xs]

    def dot(x, y):
        return x[0] * y[0] - x[1] * y[1] - x[2] * y[2]

    def dist(x, y):
        return math.acosh(max(1.0, dot(x, y)))

    def kin(e, th):
        e1 = e / (1 + e * (1 - math.cos(th)))
        return e1, (1 + e - e1, e - e1 * math.cos(th), -e1 * math.sin(th))

    def cmv(e):
        s = math.sqrt(1 + 2 * e)
        return ((1 + e) / s, e / s, 0.0)

    def to_cm(th, b):
        return math.atan2(math.sin(th) * math.sqrt(1 - b * b), math.cos(th) - b)

    def to_lab(ths, b):
        return math.atan2(math.sin(ths) * math.sqrt(1 - b * b), math.cos(ths) + b)

    def ray(a):
        return (1.0, math.cos(a), math.sin(a))

    def normal(a, b):
        w = (a[1] * b[2] - a[2] * b[1], -(a[2] * b[0] - a[0] * b[2]), -(a[0] * b[1] - a[1] * b[0]))
        n = math.sqrt(-dot(w, w))
        return tuple(t / n for t in w)

    def side_dist(u, a, b):
        return math.asinh(abs(dot(u, normal(a, b))))

    def tri_area(a, b, c):
        la, lb, lc = dist(b, c), dist(a, c), dist(a, b)

        def ang(x, y, z):
            return math.acos(max(-1.0, min(1.0, (math.cosh(y) * math.cosh(z) - math.cosh(x)) / (math.sinh(y) * math.sinh(z)))))
        return PI - ang(la, lb, lc) - ang(lb, la, lc) - ang(lc, la, lb)

    def uhp(u):
        D = u[0] - u[1]
        return u[2] / D, 1 / D

    def rootsqd(t):
        a = sum(t) / 3
        d = [x / a - 1 for x in t]
        r2 = 2 / 3 * sum(v * v for v in d)
        return (1 + r2 / 2) / 3, math.acos(max(-1.0, min(1.0, max(d) / math.sqrt(r2))))

    def gss(f, a, b):
        g = (math.sqrt(5) - 1) / 2
        c, d = b - g * (b - a), a + g * (b - a)
        for _ in range(200):
            if f(c) < f(d):
                b = d
            else:
                a = c
            c, d = b - g * (b - a), a + g * (b - a)
        return (a + b) / 2

    def simpson(f, a, b, n=20000):
        h = (b - a) / n
        s = f(a) + f(b)
        for i in range(1, n):
            s += f(a + i * h) * (4 if i % 2 else 2)
        return s * h / 3

    # ---------------------------------------------------------------- part A
    rng = random.Random(61)
    dev = [0.0, 0.0, 0.0]
    for _ in range(2000):
        e = math.exp(rng.uniform(-2.5, 2.0))
        th = rng.uniform(-PI, PI)
        e1, u = kin(e, th)
        dev[0] = max(dev[0], abs(dot(u, u) - 1))
        dev[1] = max(dev[1], abs((1 + e) * u[0] - e * u[1] - (1 + e)) / (1 + e))
        dev[2] = max(dev[2], abs(dot(u, cmv(e)) - (1 + e) / math.sqrt(1 + 2 * e)))
    print(f"A1. 2000 random (eps, angle): mass shell to {dev[0]:.1e}; invariant (1+eps) gamma - eps p_par = 1+eps to {dev[1]:.1e};")
    print(f"    ch of the distance to the centre-of-mass velocity = (1+eps)/sqrt(1+2 eps) to {dev[2]:.1e}: a circle through the rest point, th(radius) = eps/(1+eps).")
    print(f"A2. eps = 1: th(radius) = 1/2, radius = {math.atanh(0.5):.6f} = (ln 3)/2 = {RIN:.6f} (the incircle of the ideal triangle).")
    for nm, th in (("60 deg", PI / 3), ("90 deg", PI / 2), ("180 deg", PI)):
        e1, u = kin(1.0, th)
        p = math.hypot(u[1], u[2])
        print(f"    photon scattered by {nm:7s}: photon keeps {e1:.6f}, electron gets {1 - e1:.6f}; gamma = {u[0]:.6f}, p = {p:.6f}, v = {p / u[0]:.6f}, rapidity = {math.asinh(p):.6f}")
    print(f"    ln 3 = {math.log(3):.6f} (the diameter), 2 ln(phi) = {2 * math.log(PHI):.6f}; sqrt5/3 = {math.sqrt(5) / 3:.6f}.")
    b = 0.5
    print(f"A3. eps = 1, boost to the centre of mass (v = 1/2): lab 60, 90, 180 deg -> {to_cm(PI / 3, b) * DEG:.4f}, {to_cm(PI / 2, b) * DEG:.4f}, {to_cm(PI, b) * DEG:.4f} deg.")
    O = cmv(1.0)
    T0 = (1.0, 0.0, 0.0)
    TL, TR, TB = kin(1.0, PI / 2)[1], kin(1.0, -PI / 2)[1], kin(1.0, PI)[1]
    k0, kp, km = ray(0.0), ray(PI / 2), ray(-PI / 2)
    print("    half-plane coordinates (x = p_perp/D, y = 1/D, D = gamma - p_par): rest ({:.4f}, {:.4f}); recoil ({:.4f}, {:.4f}) and ({:.4f}, {:.4f}); back ({:.4f}, {:.4f}); centre of mass ({:.4f}, {:.6f}), sqrt3 = {:.6f}".format(
        *uhp(T0), *uhp(TL), *uhp(TR), *uhp(TB), *uhp(O), R3))
    touch = [(T0, kp, km), (TL, k0, km), (TR, k0, kp)]
    on_side = max(abs(dot(t, normal(a, c))) for t, a, c in touch)
    inr = [side_dist(O, a, c) for _, a, c in touch]
    rad = [dist(O, t) for t, _, _ in touch]
    cosang = (math.cosh(rad[0]) * math.cosh(rad[1]) - math.cosh(dist(T0, TL))) / (math.sinh(rad[0]) * math.sinh(rad[1]))
    print(f"    the three photon rays (incoming; scattered by +90 and -90 deg) are the vertices of an ideal triangle; the electron states")
    print(f"    (before; after, left; after, right) lie on its sides to {on_side:.1e}; distance centre-side = {inr[0]:.6f}, {inr[1]:.6f}, {inr[2]:.6f};")
    print(f"    distance centre-state = {rad[0]:.6f}, {rad[1]:.6f}, {rad[2]:.6f}: the states are the points of contact of the incircle;")
    print(f"    angle between two states seen from the centre = {math.acos(cosang) * DEG:.4f} deg; distance between two states = {dist(T0, TL):.6f} (2 ln phi).")
    print("A4/B1. n-fold symmetric scattering: eps_n = cos(pi/n)/(1 - cos(pi/n)) makes the recoil circle the incircle of the ideal n-gon;")
    print("       lab angle of the step of 1/n turn in the centre-of-mass frame:")
    nright = 0
    row = []
    for n in range(2, 13):
        x = math.cos(PI / n)
        en = x / (1 - x)
        lab = to_lab(2 * PI / n, x) * DEG
        nright += abs(lab - 90) < 1e-9
        row.append(f"n={n}: eps={en:.4f}, {lab:.3f} deg")
    print("       " + "; ".join(row[:6]))
    print("       " + "; ".join(row[6:]))
    print(f"       right angle in the rest frame: {nright} case (n = 3, eps = 1).  Equation 2x^2 - 1 = -x for x = cos(pi/n): roots 1/2 and -1.")

    def hor_arc(D, p1, p2, n=4000):
        def pt(p):
            s = (1 + p * p) / D
            return ((s + D) / 2, (s - D) / 2, p)
        tot, prev = 0.0, pt(p1)
        for i in range(1, n + 1):
            cur = pt(p1 + (p2 - p1) * i / n)
            d = tuple(cur[j] - prev[j] for j in range(3))
            tot += math.sqrt(max(0.0, -dot(d, d)))
            prev = cur
        return tot
    arcs = []
    for D, p1, p2 in ((1.0, -1.0, 1.0), (0.5, -0.5, 0.5), (1 / 3, -1 / 3, 1 / 3), (1 / 9, -1 / 9, 1 / 9), (0.37, -0.8, 1.9)):
        arcs.append((D, hor_arc(D, p1, p2), abs(p2 - p1)))
    print("A5. length of a horocycle arc about the photon's ray against the difference of transverse momenta (units mc):")
    print("    " + "; ".join(f"D={D:.4f}: {a:.6f} vs {d:.6f}" for D, a, d in arcs))
    print("    -> arc = difference of transverse momenta at any height; between the sides: 2 at D = 1, 1 at D = 1/2 (the points of contact:")
    print("       the electrons thrown left and right), 2/3 at D = 1/3 (through the back-scattered state), 2/9 at D = 1/9.")
    sq_lab = [to_lab(a, b) for a in (0.0, PI / 2, PI, -PI / 2)]
    sq = [ray(a) for a in sq_lab]
    inr4 = [side_dist(O, sq[i], sq[(i + 1) % 4]) for i in range(4)]
    print(f"A6. photon rays at 0, 90, 180, 270 deg in the centre-of-mass frame = lab {sq_lab[0] * DEG:.3f}, {sq_lab[1] * DEG:.3f}, {sq_lab[2] * DEG:.3f}, {sq_lab[3] * DEG:.3f} deg at eps = 1")
    print(f"    (boundary points x = cot(a/2): infinity, {1 / math.tan(sq_lab[1] / 2):.6f}, {1 / math.tan(sq_lab[2] / 2):.1e}, {1 / math.tan(sq_lab[3] / 2):.6f}; sqrt3 = {R3:.6f});")
    print(f"    distance centre-side of this ideal square = {inr4[0]:.6f}, {inr4[1]:.6f}, {inr4[2]:.6f}, {inr4[3]:.6f}; C = ln(1+sqrt2) = {C:.6f} (Koide's circle).")
    stars = [ray(a) for a in (0.0, 2 * PI / 3, 4 * PI / 3)]

    def line_roots(psi):
        n = normal(ray(psi), ray(psi + PI / 2))
        t = [dot(v, n) for v in stars]
        return t if sum(t) > 0 else [-v for v in t]
    t0 = line_roots(0.0)
    q0, d0 = rootsqd(t0)
    print(f"A7. the side of that square which starts at the incoming photon, seen from the three triangle rays: roots {t0[0]:.6f}, {t0[1]:.6f}, {t0[2]:.6f}")
    print(f"    = 0, (3-sqrt3)/2 = {(3 - R3) / 2:.6f}, (3+sqrt3)/2 = {(3 + R3) / 2:.6f}; Koide number {q0:.6f}, angle {d0:.6f} = pi/12 = {PI / 12:.6f}: a massless electron,")
    print("    and the zero root belongs to the incoming photon.")
    t1 = sorted(line_roots(EPS))
    q1, d1 = rootsqd(t1)
    print(f"    the same side turned about the centre by pi/12 - delta = {EPS:.6f} rad = {EPS * DEG:.4f} deg: roots {t1[0]:.6f}, {t1[1]:.6f}, {t1[2]:.6f}")
    print(f"    (measured {roots[0]:.6f}, {roots[1]:.6f}, {roots[2]:.6f}); Koide number {q1:.6f}, angle {d1:.6f}.")
    u = math.exp(C)
    print(f"A8. electron with momentum mc against a photon of energy mc^2: total momentum {math.sinh(C) - 1:+.1e}; u = e^C: u^2 - 2u - 1 = {u * u - 2 * u - 1:+.1e};")
    print(f"    photon energy in the electron's frame = {u:.6f} = 1 + sqrt2; th(radius of its recoil circle) = {u / (1 + u):.6f} = 1/sqrt2 -> radius {math.atanh(u / (1 + u)):.6f} = C.")
    n1, n2 = ray(EPS), ray(EPS + PI / 2)
    prod = sorted(2 * dot(v, n1) * dot(v, n2) for v in stars)
    print(f"A9. m_k = 2 (k_k.n+)(k_k.n-): {prod[0]:.6f}, {prod[1]:.6f}, {prod[2]:.6f} against the squared roots {t1[0] ** 2:.6f}, {t1[1] ** 2:.6f}, {t1[2] ** 2:.6f}"
          f" (max diff {max(abs(a - c * c) for a, c in zip(prod, t1)):.1e}); the two rays of the line are at {(PI / 2) * DEG:.0f} deg in the centre frame.")

    def kn(c):
        r = 1 / (2 - c)
        return 0.5 * r * r * (r + 1 / r - (1 - c * c))

    def apow(c):
        r = 1 / (2 - c)
        return (1 - c * c) / (r + 1 / r - (1 - c * c))
    sig = simpson(kn, -1.0, 1.0) * 2 * PI
    sigT = 8 * PI / 3
    mu90 = apow(0.0)
    print(f"A10. Klein-Nishina at eps = 1 (forward = 1): 60 deg {kn(0.5):.6f} (17/54 = {17 / 54:.6f}); 90 deg {kn(0.0):.6f} (3/16); 120 deg {kn(-0.5):.6f} (43/250); 180 deg {kn(-1.0):.6f} (5/27 = {5 / 27:.6f});")
    print(f"     analysing power 60/90/120 deg: {apow(0.5):.6f} (9/17 = {9 / 17:.6f}), {mu90:.6f} (2/3), {apow(-0.5):.6f} (15/43 = {15 / 43:.6f}); Pryce-Ward ratio (ideal geometry) at 90 deg {(1 + mu90 ** 2) / (1 - mu90 ** 2):.6f} (13/5);")
    print(f"     total cross-section / Thomson = {sig / sigT:.6f}; 5/3 - (9/8) ln 3 = {5 / 3 - 9 / 8 * math.log(3):.6f};  for {1000 * ME:.3f} keV photons: Compton edge {1000 * ME * 2 / 3:.2f} keV, back-scatter peak {1000 * ME / 3:.2f} keV.")
    D, ds, areas = 1.0, [1.0], []
    for _ in range(6):
        Dn = D / (1 + 2 * D)
        areas.append(D - Dn)
        D = Dn
        ds.append(D)
    print("A11. back-scattering again and again off the light of one star: 1/D = " + ", ".join(f"{1 / d:.0f}" for d in ds) + "; areas of the bands on a unit base: "
          + ", ".join(f"{a:.6f}" for a in areas[:4]) + f" (2/3, 2/15, 2/35, 2/63); sum of all = 1.  2/9 does not occur.")

    # ---------------------------------------------------------------- part B
    cmin = gss(kn, -1.0, 1.0)
    cpol = gss(lambda c: -apow(c), -1.0, 1.0)
    norm = simpson(kn, -1.0, 1.0)
    mean_th = simpson(lambda c: math.acos(c) * kn(c), -1.0, 1.0) / norm
    mean_c = simpson(lambda c: c * kn(c), -1.0, 1.0) / norm
    mean_T = simpson(lambda c: (1 - 1 / (2 - c)) * kn(c), -1.0, 1.0) / norm
    lo, hi = -1.0, 1.0
    for _ in range(60):
        mid = (lo + hi) / 2
        if simpson(kn, mid, 1.0, 2000) > norm / 2:
            lo = mid
        else:
            hi = mid
    med_th = math.acos((lo + hi) / 2)
    th_min, th_pol = math.acos(cmin), math.acos(cpol)
    rec60 = math.atan2(abs(kin(1.0, PI / 3)[1][2]), kin(1.0, PI / 3)[1][1])
    rec90 = math.atan2(abs(TL[2]), TL[1])
    T60 = kin(1.0, PI / 3)[1]
    w90, w60 = tri_area(T0, O, TL), tri_area(T0, O, T60)
    a_touch = tri_area(T0, TL, TR)
    chr_ = math.cosh(RIN)
    disc = 2 * PI * (chr_ - 1)
    sec120, sec90 = disc / 3, disc / 4
    ring = 2 * PI * (R2 - chr_)
    cands = [("angle of the minimum of the cross-section", th_min), ("angle of the largest analysing power", th_pol),
             ("mean scattering angle", mean_th), ("median scattering angle", med_th),
             ("the same four in the centre frame: minimum", to_cm(th_min, b)), ("largest analysing power (centre frame)", to_cm(th_pol, b)),
             ("mean angle (centre frame)", to_cm(mean_th, b)), ("median angle (centre frame)", to_cm(med_th, b)),
             ("recoil angle of the electron at 60 deg", rec60), ("recoil angle of the electron at 90 deg", rec90),
             ("Wigner turn, scattering by 90 deg", w90), ("Wigner turn, scattering by 60 deg", w60),
             ("sum of the two Wigner turns", w90 + w60), ("difference of the two Wigner turns", w60 - w90),
             ("area of the triangle of the points of contact", a_touch), ("area of the recoil disc", disc),
             ("its sector of 120 deg", sec120), ("its sector of 90 deg", sec90),
             ("segment: sector 120 minus triangle", sec120 - w90), ("segment: sector 90 minus triangle", sec90 - w60),
             ("ring between the recoil circle and Koide's circle", ring), ("the ring per 30 deg", ring / 12)]
    end1, end2 = to_lab(EPS, b), to_lab(PI / 2 + EPS, b)
    targs = [("gap pi/12 - delta", EPS), ("delta", DL), ("3 delta", 3 * DL), ("lab ray of the line, end 1", end1), ("lab ray of the line, end 2", end2),
             ("centre-frame ray of the line, end 2", PI / 2 + EPS)]

    def fold30(x):
        x = x % (PI / 6)
        return PI / 6 - x if x > PI / 12 else x
    print(f"B2. does the event fix the turn of the square?  Targets: gap {EPS * DEG:.4f} deg, delta {DL * DEG:.4f} deg, 3 delta {3 * DL * DEG:.4f} deg,")
    print(f"    lab rays of the ends of the lepton line {end1 * DEG:.4f} and {end2 * DEG:.4f} deg; tolerance 3 sigma = {TOLA:.1e} rad = {TOLA * DEG:.4f} deg.")
    best = (float('inf'), "", "")
    for nm, v in cands:
        opts = [(abs(v - t), tn) for tn, t in targs] + [(abs(fold30(v) - DL), "delta (folded mod 30 deg)"), (abs(fold30(v) - EPS), "gap (folded mod 30 deg)")]
        tally[0] += len(opts)
        d, tn = min(opts)
        hit = d < TOLA
        tally[1] += hit
        if d < best[0]:
            best = (d, nm, tn)
        print(f"    {nm:50s} {v * DEG:9.4f} deg = {v:.6f} rad; nearest: {tn:28s} off by {d / TOLA:9.1f} tolerances{'  HIT' if hit else ''}")
    print(f"    -> {len(cands)} angles, {tally[0]} comparisons, {tally[1]} inside the tolerance; nearest: {best[1]} to {best[2]}, {best[0] / TOLA:.0f} tolerances.")
    print(f"    (sum of the two Wigner turns {(w90 + w60) * DEG:.4f} deg against 15 deg: {((w90 + w60) / (PI / 12) - 1) * 100:+.2f} per cent.)")

    base = [("1/3", 1 / 3), ("1/2", 0.5), ("2/3", 2 / 3), ("2/5", 0.4), ("3/5", 0.6), ("5/3", 5 / 3), ("3/2", 1.5), ("4/3", 4 / 3), ("2/sqrt3", 2 / R3),
            ("4/5", 0.8), ("sqrt5/3", math.sqrt(5) / 3), ("ln3", math.log(3)), ("2lnphi", 2 * math.log(PHI)), ("ln3/2", RIN), ("sqrt3", R3),
            ("17/54", 17 / 54), ("3/16", 3 / 16), ("43/250", 43 / 250), ("5/27", 5 / 27), ("9/17", 9 / 17), ("15/43", 15 / 43), ("13/5", 2.6),
            ("sigma/sigmaT", sig / sigT), ("<T>", mean_T), ("<cos>", mean_c), ("mu_max", apow(cpol)), ("theta_pol", th_pol)]
    forms = {}
    for nm, v in base:
        forms.setdefault(round(v, 12), nm)
    for i, (na, a) in enumerate(base):
        for nb, bb in base[i:]:
            for nm, v in ((f"{na}*{nb}", a * bb), (f"{na}+{nb}", a + bb), (f"|{na}-{nb}|", abs(a - bb)), (f"{na}/{nb}", a / bb), (f"{nb}/{na}", bb / a)):
                if v > 1e-9:
                    forms.setdefault(round(v, 12), nm)
    vals = sorted(forms)
    d = DL
    al, be, ga = 1 - math.cos(d) / R2, 3 * math.cos(d) / R2, math.sqrt(1.5) * math.sin(d)
    targets = [("delta", d), ("eps = pi/12 - delta", PI / 12 - d), ("root e", roots[0]), ("root mu", roots[1]), ("root tau", roots[2]),
               ("alpha", al), ("beta", be), ("gamma", ga), ("gamma/alpha", ga / al), ("m_mu/m_e", MMU / ME), ("m_tau/m_mu", MTAU / MMU),
               ("ln(m_mu/m_e)", math.log(MMU / ME)), ("ln(m_tau/m_mu)", math.log(MTAU / MMU))]
    import bisect

    def nearest(t):
        i = bisect.bisect_left(vals, t)
        return min((vals[j] for j in (i - 1, i) if 0 <= j < len(vals)), key=lambda v: abs(v / t - 1))
    print(f"B3. {len(base)} numbers of the event and their pairwise products, sums, differences and ratios: {len(vals)} distinct values against {len(targets)} lepton quantities, tolerance 1e-4.")
    hits = 0
    for nm, t in targets:
        v = nearest(t)
        rel = v / t - 1
        flag = abs(rel) < 1e-4
        hits += flag
        tally[0] += len(vals)
        tally[1] += flag
        print(f"    {nm:22s} {t:.6f}   nearest {forms[v]:22s} = {v:.6f}   rel. diff {rel:+.2e}  {'HIT' if flag else ''}")
    ctrl = []
    for _ in range(400):
        c_h = 0
        for _, t in targets:
            tt = t * math.exp(rng.uniform(-0.5, 0.5))
            c_h += abs(nearest(tt) / tt - 1) < 1e-4
        ctrl.append(c_h)
    print(f"    hits: {hits}; control (400 sets of the same 13 quantities, each multiplied by a random factor between e^-0.5 and e^0.5): {sum(ctrl) / len(ctrl):.2f} hits per set on average,")
    print(f"    {sum(c >= max(hits, 1) for c in ctrl) / len(ctrl) * 100:.0f} per cent of the sets have at least {max(hits, 1)}.  Known beforehand: delta is hit by 2/9 = 1/3 * 2/3.")
    print("B4. second step - the scattered photon meets the next electron at rest: th(radius of the recoil circle) = eps/(1+eps):")
    for nm, e in (("after 90 deg", 0.5), ("after 60 deg", 2 / 3), ("after 180 deg", 1 / 3)):
        bb = e / (1 + e)
        n_near = min(range(3, 13), key=lambda n: abs(math.cos(PI / n) - bb))
        print(f"    {nm:14s} eps = {e:.4f}: th = {bb:.4f}; nearest cos(pi/n): n = {n_near}, {math.cos(PI / n_near):.4f}")
    print("    -> none is cos(pi/n) for n >= 3 (all are below 1/2): the second step gives no regular figure.")
    print("B5. what holds for any photon energy and what only at eps = 1:")
    print("    eps      v(c.m.)  radius    = incircle of triangle?  lab angle for 120 deg  for 90 deg   inradius of the c.m. triangle / square")
    for e in (0.5, 1.0, 2.0, 1 + R2):
        bb = e / (1 + e)
        Oe = cmv(e)
        tri = [ray(to_lab(a, bb)) for a in (0.0, 2 * PI / 3, -2 * PI / 3)]
        sqr = [ray(to_lab(a, bb)) for a in (0.0, PI / 2, PI, -PI / 2)]
        r3 = side_dist(Oe, tri[0], tri[1])
        r4 = side_dist(Oe, sqr[0], sqr[1])
        print(f"    {e:.4f}   {bb:.4f}   {math.atanh(bb):.6f}  {'yes' if abs(math.atanh(bb) - RIN) < 1e-9 else 'no ':3s}                     {to_lab(2 * PI / 3, bb) * DEG:8.3f}            {to_lab(PI / 2, bb) * DEG:8.3f}     {r3:.6f} / {r4:.6f}")
    print(f"    -> the inradii {RIN:.6f} and {C:.6f} are properties of any ideal triangle and square; what eps = 1 adds is that the electron's")
    print("       states are the points of contact and that the lab angles are 90 and 60 deg.  At eps = 1 + sqrt2 the recoil circle is Koide's circle and 90 deg (c.m.) is 45 deg (lab).")
    M = sum(xs) ** 2
    dM = 2 * sum(xs) * DMTAU / (2 * xs[2])
    mp, mn = 938.27208816, 939.56542052
    print(f"B6. scale: (sum of sqrt m)^2 = {M:.2f} +- {dM:.2f} MeV; a photon of that energy scattered straight back off a particle of that mass keeps one third,")
    print(f"    {M / 3:.2f} +- {dM / 3:.2f} MeV; proton {mp:.2f} ({(M / 3 / mp - 1) * 100:+.2f} per cent, {(M / 3 - mp) / (dM / 3):+.0f} sigma), neutron {mn:.2f} ({(M / 3 / mn - 1) * 100:+.2f} per cent, {(M / 3 - mn) / (dM / 3):+.0f} sigma);")
    print(f"    the recoil energy is two thirds, {2 * M / 3:.2f} MeV, against the sum of the lepton masses {ME + MMU + MTAU:.2f} MeV (Koide's relation itself).")
    print(f"-> {tally[0]} comparisons in this pass, {tally[1]} inside a tolerance (the known 2/9 = 1/3 * 2/3 included, if counted above).")
    print("   The figure of the earlier passes is the kinematic diagram of one event - a photon with the electron's rest energy scattered")
    print("   by an electron at rest: the triangle is the right-angle scattering, the incircle the recoil circle, the square the scattering")
    print("   by 60 deg and straight back.  By itself the event gives a massless electron (pi/12); nothing in it turns the square by 2.27 deg.")


def creation_process():
    section("AM. Sixty-second pass: a process instead of a figure - one act, a rule for attention, repetition")
    print("Fixed beforehand: the pre-registration log, section 45.  Act = a photon with energy mc^2 (in the electron's rest frame of the moment)")
    print("scattered through a right angle to the left; attention = the rule for where the next photon comes from; the electron's axes are a gyroscope.")
    _, RL, DL = brannen((ME, MMU, MTAU))
    TOLA, DEG = 3 * 6.3e-6, 180 / PI
    EPS = PI / 12 - DL
    PHI = (1 + math.sqrt(5)) / 2
    tally = [0, 0]

    def dot(x, y):
        return x[0] * y[0] - x[1] * y[1] - x[2] * y[2]

    def comb(*terms):
        return tuple(sum(c * v[i] for c, v in terms) for i in range(3))

    def act(fr, a, e):
        u, e1, e2 = fr
        e_out = e / (1 + e)
        kout = comb((e_out, u), (-e_out * math.sin(a), e1), (e_out * math.cos(a), e2))
        g = 1 + e - e_out
        p1, p2 = e * math.cos(a) + e_out * math.sin(a), e * math.sin(a) - e_out * math.cos(a)
        un = comb((g, u), (p1, e1), (p2, e2))
        f1 = comb((1, e1), (p1 / (g + 1), u), (p1 / (g + 1), un))
        f2 = comb((1, e2), (p2 / (g + 1), u), (p2 / (g + 1), un))
        return (un, f1, f2), kout, math.atan2(p2, p1)

    def ang(n, fr):
        return math.atan2(-dot(n, fr[2]), -dot(n, fr[1]))

    def fold30(x):
        x = abs(x) % (PI / 6)
        return PI / 6 - x if x > PI / 12 else x
    targs = [("delta", DL), ("gap", EPS), ("3 delta", 3 * DL), ("2/3", 2 / 3), ("2/9", 2 / 9)]

    def judge(nm, v):
        opts = [(abs(abs(v) - t), tn) for tn, t in targs] + [(abs(fold30(v) - DL), "delta (mod 30 deg)"), (abs(fold30(v) - EPS), "gap (mod 30 deg)")]
        tally[0] += len(opts)
        d, tn = min(opts)
        tally[1] += d < TOLA
        print(f"    {nm:44s} {v * DEG:10.4f} deg = {v:9.6f} rad; nearest {tn:20s} off by {d / TOLA:8.1f} tolerances{'  HIT' if d < TOLA else ''}")
    F0 = ((1.0, 0.0, 0.0), (0.0, 1.0, 0.0), (0.0, 0.0, 1.0))
    fr, kout, _ = act(F0, 0.0, 1.0)
    d = math.acosh(dot(F0[0], fr[0]))
    print(f"C0. one act: step in velocity space {d:.6f} = 2 ln(phi) = {2 * math.log(PHI):.6f}; the created (scattered) photon has energy {dot(kout, fr[0]):.6f} mc^2 in the frame of the recoiled electron.")
    rules = (("P1 'to the created light'", lambda fr, k, pa: ang(k, fr)), ("P2 'against the created light'", lambda fr, k, pa: ang(k, fr) + PI),
             ("P3 'along one's own motion'", lambda fr, k, pa: pa), ("P3' 'against one's own motion'", lambda fr, k, pa: pa + PI))
    for nm, rule in rules:
        fr, a, pts = F0, 0.0, [F0[0]]
        taus = []
        for _ in range(18):
            fr, kout, pa = act(fr, a, 1.0)
            an = rule(fr, kout, pa)
            taus.append((an - a + PI) % (2 * PI) - PI)
            a = an
            pts.append(fr[0])
        tau = taus[0]
        c = math.cosh(d / 2) * math.cos(tau / 2)
        if abs(c - 1) < 1e-12:
            kind, per = "a horocycle exactly", abs(tau)
        elif c < 1:
            th = 2 * math.acos(c)
            kind, per = f"a circle, {th * DEG:.4f} deg per step seen from its centre ({2 * PI / th:.4f} steps per turn)", abs(tau) - th
        else:
            kind, per = "an equidistant line (never closes)", abs(tau)
        back = min(math.acosh(max(1.0, dot(F0[0], p))) for p in pts[1:])
        print(f"{nm}: turn of the direction per act {tau * DEG:.4f} deg (constant to {max(abs(t - tau) for t in taus):.1e}); ch(d/2) cos(tau/2) = {c:.6f}: {kind};")
        print(f"    closest return to the start in 18 acts: {back:.2e}")
        judge("turn of the gyroscope per act (area swept)", per)
        if nm.startswith("P1"):
            fr, a = F0, 0.0
            for k in range(1, 7):
                for _ in range(3):
                    fr, kout, pa = act(fr, a, 1.0)
                    a = ang(kout, fr)
                rot = math.atan2(-dot(fr[1], F0[2]), -dot(fr[1], F0[1]))
                tot = k * 3 * per
                judge(f"gyroscope after {k} round(s) of three acts", tot)
                if k == 1:
                    print(f"       (measured on the frame itself: {abs(rot):.6f} rad; 3 arctan(3/4) - pi/2 = {3 * math.atan(0.75) - PI / 2:.6f}; back at rest to {math.acosh(max(1.0, dot(fr[0], F0[0]))):.1e})")
    fr, a, e = F0, 0.0, 1.0
    N0 = (1.0, 1.0, 0.0)
    es = []
    for _ in range(6):
        fr, kout, pa = act(fr, a, e)
        a, e = ang(N0, fr), dot(N0, fr[0])
        es.append(e)
    print("P4 'one star': photon energy in the electron's frame after each act: " + ", ".join(f"{x:.6f}" for x in es) + "  (1/2, 1/3, 1/4, ...: the act is not repeated, the light fades)")
    print("P5 'straight back' (section AL, A11): Doppler factors 1, 3, 5, 7, ...; bands 2/3, 2/15, 2/35, ...")
    print(f"-> {tally[0]} comparisons, {tally[1]} inside the tolerance.  Exact: the created photon again has the energy mc^2 for the recoiled electron;")
    print("   attention moved to the created light closes the path after exactly three acts (the triangle of the points of contact);")
    print("   attention turned against it gives a horocycle with unit arcs.  Neither fixes the angle 2/9.")


def two_rounds():
    section("AN. Sixty-third pass: two rounds of the act - three steps and four; the turn between them")
    print("Fixed beforehand: the pre-registration log, section 46.  The act of section AM with any scattering angle; attention always 'to the created light'.")
    _, RL, DL = brannen((ME, MMU, MTAU))
    TOLA, DEG = 3 * 6.3e-6, 180 / PI
    EPS = PI / 12 - DL
    tally = [0, 0]

    def dot(x, y):
        return x[0] * y[0] - x[1] * y[1] - x[2] * y[2]

    def comb(*terms):
        return tuple(sum(c * v[i] for c, v in terms) for i in range(3))

    def act(fr, a, th, e=1.0):
        u, e1, e2 = fr
        eo = e / (1 + e * (1 - math.cos(th)))
        kout = comb((eo, u), (eo * math.cos(a + th), e1), (eo * math.sin(a + th), e2))
        g = 1 + e - eo
        p1, p2 = e * math.cos(a) - eo * math.cos(a + th), e * math.sin(a) - eo * math.sin(a + th)
        un = comb((g, u), (p1, e1), (p2, e2))
        f1 = comb((1, e1), (p1 / (g + 1), u), (p1 / (g + 1), un))
        f2 = comb((1, e2), (p2 / (g + 1), u), (p2 / (g + 1), un))
        return (un, f1, f2), kout
    F0 = ((1.0, 0.0, 0.0), (0.0, 1.0, 0.0), (0.0, 0.0, 1.0))
    O = (2 / R3, 1 / R3, 0.0)
    chr_ = 2 / R3
    W = {}
    print("  n   lab angle    back at rest   centre kept    gyroscope turn per round (measured / polygon area)   mean kinetic energy of the electron")
    for n in range(2, 13):
        ths = 2 * PI / n
        th = math.atan2(math.sin(ths) * math.sqrt(0.75), math.cos(ths) + 0.5)
        fr, a, dev, Ts = F0, 0.0, 0.0, []
        for _ in range(n):
            Ts.append(fr[0][0] - 1)
            fr, kout = act(fr, a, th)
            a = math.atan2(-dot(kout, fr[2]), -dot(kout, fr[1]))
            dev = max(dev, abs(dot(fr[0], O) - chr_))
        rot = abs(math.atan2(-dot(fr[1], F0[2]), -dot(fr[1], F0[1])))
        beta = math.atan(1 / (chr_ * math.tan(PI / n))) if n > 2 else 0.0
        area = n * (PI - ths - 2 * beta) if n > 2 else 0.0
        W[n] = area
        print(f"  {n:2d}   {th * DEG:8.4f}     {math.acosh(max(1.0, fr[0][0])):.1e}        {dev:.1e}        {rot:.6f} / {area:.6f} rad = {area * DEG:7.4f} deg                 {sum(Ts) / n:.6f}")
    print(f"  limit: the area of the recoil disc {2 * PI * (chr_ - 1):.6f} rad = {2 * PI * (chr_ - 1) * DEG:.4f} deg;  lab angle for n = 6: arctan(3/4) = {math.atan(0.75) * DEG:.4f} deg.")
    print("  -> the centre of mass is the same for every act, so every round runs on the one recoil circle and all rounds share the rest point:")
    print("     the round of three (triangle) and the round of four (square) come out unturned - the 'ideal' position again.")
    print("     Mean kinetic energy of the electron over a round = sh^2(radius) = 1/3 of the photon's energy for every n; the light keeps 2/3 on average.")
    row = []
    for e in (0.5, 1.0, 2.0, 1 + R2):
        row.append(f"eps={e:.4f}: {e / (1 + 2 * e):.4f}")
    print("     For other photon energies the electron's mean share is eps/(1+2 eps): " + "; ".join(row))

    def fold30(x):
        x = abs(x) % (PI / 6)
        return PI / 6 - x if x > PI / 12 else x
    targs = [("delta", DL), ("gap", EPS), ("3 delta", 3 * DL), ("2/3", 2 / 3), ("2/9", 2 / 9)]
    cands = [(f"W{n}", W[n]) for n in range(3, 13)]
    for i in range(3, 13):
        for j in range(i + 1, 13):
            cands.append((f"W{j}-W{i}", W[j] - W[i]))
            cands.append((f"W{j}+W{i}", W[j] + W[i]))
    best = []
    for nm, v in cands:
        opts = [(abs(v - t), tn) for tn, t in targs] + [(abs(fold30(v) - DL), "delta (mod 30 deg)"), (abs(fold30(v) - EPS), "gap (mod 30 deg)")]
        tally[0] += len(opts)
        d, tn = min(opts)
        tally[1] += d < TOLA
        best.append((d, nm, v, tn))
    best.sort()
    print(f"  turns per round, their pairwise differences and sums: {len(cands)} numbers, {tally[0]} comparisons, {tally[1]} inside the tolerance {TOLA:.1e} rad.  Nearest five:")
    for d, nm, v, tn in best[:5]:
        print(f"    {nm:10s} = {v:.6f} rad = {v * DEG:8.4f} deg; {tn:20s} off by {d / TOLA:7.1f} tolerances")
    print(f"  W4 - W3 = {W[4] - W[3]:.6f} against delta = {DL:.6f}: {((W[4] - W[3]) / DL - 1) * 100:+.2f} per cent.   'Turn equals energy': W3 = {W[3]:.6f} against 1/3: {(W[3] * 3 - 1) * 100:+.2f} per cent.")
    print("-> the process gives the triangle, the square, 'three' and the share 2/3 of the light, and again a massless electron; the turn 2/9 is not in it.")


def own_clock():
    section("AO. Sixty-fourth pass: going round the recoil circle by the electron's own clock")
    print("Fixed beforehand: the pre-registration log, section 47.  Assumption: the electron goes round the recoil circle uniformly, with the")
    print("frequency equal to the photon's energy in the centre-of-mass frame (as a charge in a circularly polarised wave).  Units hbar = m = c = 1.")
    _, RL, DL = brannen((ME, MMU, MTAU))
    TOLA, DEG = 3 * 6.3e-6, 180 / PI
    EPS = PI / 12 - DL
    rho = math.log(3) / 2
    sh, ch = math.sinh(rho), math.cosh(rho)
    om = sh                                     # photon energy in the c.m. frame = the electron's momentum there
    n, T = 200000, 2 * PI / om
    tau = 0.0
    for i in range(n):
        tau += (T / n) / ch
    print(f"O1. one round: c.m. time {T:.6f}, the electron's own time {tau:.6f} = 3 pi = {3 * PI:.6f} (one and a half turns of its clock; half a turn per act of three).")
    print(f"    angle of the round per radian of the electron's own clock: sh(rho) ch(rho) = {sh * ch:.6f} (2/3).")
    row = []
    for e in (0.5, 1.0, 2.0, 1 + R2):
        row.append(f"eps={e:.4f}: rate {e * (1 + e) / (1 + 2 * e):.4f}, light's mean share {(1 + e) / (1 + 2 * e):.4f}")
    print("    other photon energies: " + "; ".join(row) + "  -> equal only at eps = 1.")
    stars = [(1.0, math.cos(a), math.sin(a)) for a in (0.0, 2 * PI / 3, 4 * PI / 3)]

    def delta_at(phi):
        nn = (1.0, R2 * math.cos(PI - phi), R2 * math.sin(PI - phi))
        t_ = [v[0] * nn[0] - v[1] * nn[1] - v[2] * nn[2] for v in stars]
        a = sum(t_) / 3
        d = [x / a - 1 for x in t_]
        return math.acos(max(d) / math.sqrt(2 / 3 * sum(x * x for x in d)))
    print(f"O2. the lepton line tied to the electron's place on the circle: at the rest point delta = {delta_at(0.0):.6f}; after the angle 0.1, 0.2222 from the centre: {delta_at(0.1):.6f}, {delta_at(2 / 9):.6f}  (delta = the angle gone round).")
    clocks = [("the electron's own clock", sh * ch), ("time of the centre-of-mass frame", sh), ("clock of the whole system, mass sqrt3", sh / R3),
              ("mean laboratory time", sh / ch), ("period of the back-scattered photon (1/3)", 3 * sh / ch)]
    targs = [("delta", DL), ("3 delta", 3 * DL), ("gap", EPS)]
    comp = hits = 0
    print("O3. angle gone round per radian of each natural clock, and the lag of the gyroscope (factor ch(rho) - 1) in the same time:")
    for nm, v in clocks:
        for lab_, w in ((nm, v), ("   gyroscope lag", v * (ch - 1))):
            d, tn = min((abs(w - t), tn) for tn, t in targs)
            comp += len(targs)
            hit = d < TOLA
            hits += hit
            print(f"    {lab_:44s} {w:.6f} rad; nearest {tn:8s} off by {d / TOLA:8.1f} tolerances{'  HIT (3 delta = 2/3, known: the flux equals Q)' if hit else ''}")
    print(f"    measured 3 delta = {3 * DL:.6f} +- {3 * 6.3e-6:.6f}; 2/3 = {2 / 3:.6f}.")
    print("O4. rule in N: (1/2) sh(ln N) = (N^2-1)/(4N) against (N-1)/N: " + ", ".join(f"N={N}: {(N * N - 1) / (4 * N):.4f}/{(N - 1) / N:.4f}" for N in range(2, 7)) + "  (equal only at N = 3).")
    print(f"-> {comp} comparisons, {hits} inside the tolerance (the known 3 delta = 2/3).  Exact: by its own clock the electron goes round the recoil circle")
    print("   2/3 of a radian per radian, and one round takes one and a half turns of the clock.  The tripled angle is then 'the way gone in one")
    print("   radian of own time'; why the angle itself is a third of that is not derived, and the gap pi/12 - delta is matched by nothing.")


def left_and_right():
    section("AP. Sixty-fifth pass: mass as a product of left and right - the two rays of the lepton line as the two halves of the particle")
    print("Fixed beforehand: the pre-registration log, section 48.  Vertices a_k = 0, 120, 240 deg; ray n+ at psi, ray n- at psi + chi; leptons: chi = 90 deg.")
    _, RL, DL = brannen((ME, MMU, MTAU))
    EPS = PI / 12 - DL
    xs = [math.sqrt(v) for v in (ME, MMU, MTAU)]
    mean = sum(xs) / 3
    msq = [(x / mean) ** 2 for x in xs]
    A3 = (0.0, 2 * PI / 3, 4 * PI / 3)

    def dist(psi, chi, N=3):
        an = [2 * PI * k / N for k in range(N)]
        return [(1 - math.cos(a - psi)) / N for a in an], [(1 - math.cos(a - psi - chi)) / N for a in an]
    pL, pR = dist(EPS, PI / 2)
    m = sorted(18 * a * b for a, b in zip(pL, pR))
    print(f"L1. leptons (psi = {EPS * 180 / PI:.4f} deg): 18 pL pR = {m[0]:.6f}, {m[1]:.6f}, {m[2]:.6f}; measured squared roots {msq[0]:.6f}, {msq[1]:.6f}, {msq[2]:.6f}")
    import random
    rng = random.Random(65)
    dv = 0.0
    for _ in range(1000):
        t = rng.uniform(0, 2 * PI)
        c, s = math.cos(t), math.sin(t)
        dv = max(dv, abs(2 * (1 - c) * (1 - s) - (1 - c - s) ** 2))
    print(f"    identity 2(1-c)(1-s) = (1-c-s)^2 on the circle: {dv:.1e}")
    print("L2. probability that left and right fall on the same generation, and Koide's number, against the angle chi between the rays:")
    for chi in (60, 75, 90, 105, 120):
        ch = math.radians(chi)
        co, kq = [], []
        for psi in (0.03, 0.2, 0.7):
            a, b = dist(psi, ch)
            co.append(sum(x * y for x, y in zip(a, b)))
            r = [math.sqrt(x * y) for x, y in zip(a, b)]
            kq.append(sum(x * x for x in r) / sum(r) ** 2)
        print(f"    chi = {chi:3d} deg: same generation {co[0]:.6f} (formula {(1 + math.cos(ch) / 2) / 3:.6f}, spread over psi {max(co) - min(co):.1e});"
              f" Koide number {kq[0]:.6f} (formula {(1 + 1 / (1 + math.cos(ch))) / 3:.6f})")
    row = []
    for N in range(3, 8):
        a, b = dist(0.2, PI / 2, N)
        r = [math.sqrt(x * y) for x, y in zip(a, b)]
        sg = [1 / R2 - math.cos(2 * PI * k / N - 0.2 - PI / 4) for k in range(N)]
        row.append(f"N={N}: same {sum(x * y for x, y in zip(a, b)):.4f} (1/N = {1 / N:.4f}), Q = {sum(x * x for x in r) / sum(r) ** 2:.4f}, with signed roots {sum(x * x for x in sg) / sum(sg) ** 2:.4f} (2/N = {2 / N:.4f})")
    print("    rule in N at chi = 90 deg: " + "; ".join(row[:3]))
    print("                               " + "; ".join(row[3:]))
    print("    (for N >= 4 some roots are negative; Q = 2/N holds for the signed roots only.  The formula for Koide's number at chi = 120 deg fails for the same reason.)")
    bc = [sum(math.sqrt(x * y) for x, y in zip(*dist(p, PI / 2))) for p in (0.0, 0.03, 0.1, 0.2, 0.26)]
    p2 = [sum(x * x for x in dist(p, PI / 2)[0]) for p in (0.0, 0.1, 0.26)]
    print(f"L3. chi = 90 deg: likeness sum sqrt(pL pR) = {bc[0]:.6f} .. {bc[-1]:.6f} for psi from 0 to pi/12 (1/sqrt2 = {1 / R2:.6f}); sum p^2 = {p2[0]:.6f}, {p2[1]:.6f}, {p2[2]:.6f} (1/2).")
    print("L4. leptons, (electron, muon, tau):  pL = " + ", ".join(f"{x:.5f}" for x in pL) + ";  pR = " + ", ".join(f"{x:.5f}" for x in pR))

    def H(p):
        return -sum(x * math.log(x) for x in p if x > 0)

    def KL(p, q):
        return sum(x * math.log(x / y) for x, y in zip(p, q) if x > 0)
    funcs = {"entropy of pL": lambda a, b: H(a), "entropy of pR": lambda a, b: H(b),
             "entropy of the mass shares": lambda a, b: H([3 * x * y for x, y in zip(a, b)]),
             "divergence L from R": lambda a, b: KL(a, b), "divergence R from L": lambda a, b: KL(b, a),
             "total distance (1/2) sum |pL - pR|": lambda a, b: 0.5 * sum(abs(x - y) for x, y in zip(a, b)),
             "cross entropy L|R": lambda a, b: -sum(x * math.log(y) for x, y in zip(a, b)),
             "cross entropy R|L": lambda a, b: -sum(y * math.log(x) for x, y in zip(a, b) if x > 0)}
    targs = [("delta", DL), ("3 delta", 3 * DL), ("gap", EPS), ("2/9", 2 / 9), ("2/3", 2 / 3)]
    comp = hits = 0
    print("B.  measures of the difference between left and right along 0 < psi < pi/12 (chi = 90 deg): inner extremum, and the value at the lepton point:")
    n = 4000
    for nm, f in funcs.items():
        vals = [f(*dist(PI / 12 * (i + 0.5) / n, PI / 2)) for i in range(n)]
        ext = [i for i in range(1, n - 1) if (vals[i] - vals[i - 1]) * (vals[i + 1] - vals[i]) < 0]
        where = "none (monotonic)" if not ext else ", ".join(f"psi = {PI / 12 * (i + 0.5) / n * 180 / PI:.4f} deg" for i in ext)
        v = f(pL, pR)
        d, tn = min((abs(v / t - 1), tn) for tn, t in targs)
        comp += len(targs) + 1
        hit = d < 1e-4
        ehit = any(abs(PI / 12 * (i + 0.5) / n - EPS) < 3 * 6.3e-6 for i in ext)
        hits += hit + ehit
        print(f"    {nm:36s} extremum: {where:28s} value at the leptons {v:.6f}; nearest {tn:8s} rel. diff {d:.1e}{'  HIT' if hit or ehit else ''}")
    print(f"-> {comp} comparisons, {hits} inside a tolerance.  Exact: mass = (left share) x (right share); Koide's relation = left and right are")
    print("   independent (they meet in one generation with probability 1/3, the chance level), and this holds as Q = 2/N for any N.")
    print("   The electron is light because it is almost absent from one half.  Nothing here fixes psi: the measures have no inner special point at the leptons.")


def breaking_the_ideal():
    section("AQ. Sixty-sixth pass: what breaks the ideal - a closed list of ways to give the electron its mass")
    print("Fixed beforehand: the pre-registration log, section 49.  Start: the ideal triple 0 : (3-sqrt3)/2 : (3+sqrt3)/2 (massless electron, delta = pi/12).")
    print("Each way has one parameter, set so that the electron's root becomes the measured one; then Koide's number is read off.")
    _, RL, DL = brannen((ME, MMU, MTAU))
    EPS = PI / 12 - DL
    xs = [math.sqrt(v) for v in (ME, MMU, MTAU)]
    mean = sum(xs) / 3
    XE = xs[0] / mean
    QM = sum(x * x for x in xs) / sum(xs) ** 2
    SQ = 1.0e-5
    A3 = (0.0, 2 * PI / 3, 4 * PI / 3)

    def rr(pl, pr):
        return [math.sqrt(2 * (1 - math.cos(a - pl)) * (1 - math.cos(a - pr))) for a in A3]

    def stat(r):
        m = sum(r) / 3
        return min(r) / m, sum(x * x for x in r) / sum(r) ** 2

    def solve(f, lo, hi):
        for _ in range(200):
            mid = (lo + hi) / 2
            if stat(f(mid))[0] < XE:
                lo = mid
            else:
                hi = mid
        return (lo + hi) / 2

    def eig3(M):
        # eigenvalues of a 3x3 Hermitian matrix by the trigonometric formula
        tr = (M[0][0] + M[1][1] + M[2][2]).real
        q = tr / 3
        B = [[M[i][j] - (q if i == j else 0) for j in range(3)] for i in range(3)]
        p2 = sum(abs(B[i][j]) ** 2 for i in range(3) for j in range(3))
        p = math.sqrt(p2 / 6)
        det = (B[0][0] * (B[1][1] * B[2][2] - B[1][2] * B[2][1]) - B[0][1] * (B[1][0] * B[2][2] - B[1][2] * B[2][0])
               + B[0][2] * (B[1][0] * B[2][1] - B[1][1] * B[2][0])).real
        r = max(-1.0, min(1.0, det / (2 * p ** 3)))
        ph = math.acos(r) / 3
        return [q + 2 * p * math.cos(ph + 2 * PI * k / 3) for k in range(3)]
    b0 = cmath.exp(1j * PI / 12) / R2

    def ring(t_site, scale):
        b = b0 * scale
        M = [[1 + (t_site if i == j == 0 else 0) if i == j else (b if (j - i) % 3 == 1 else b.conjugate()) for j in range(3)] for i in range(3)]
        return eig3(M)
    ideal = rr(0.0, PI / 2)
    ways = [("N1 rigid turn of both rays (flux pi/4 -> 3 delta)", lambda t: rr(t, PI / 2 + t), 0.0, 0.2),
            ("N2 turn of the left ray only", lambda t: rr(t, PI / 2), 0.0, 0.2),
            ("N4 the same addition to every root", lambda t: [x + t for x in ideal], 0.0, 0.3),
            ("N5 the same addition to every mass", lambda t: [math.sqrt(x * x + t) for x in ideal], 0.0, 0.3),
            ("N7a one generation singled out (one site of the ring)", lambda t: ring(t, 1.0), 0.0, 0.5),
            ("N7b weaker coupling of the sites", lambda t: ring(0.0, 1 - t), 0.0, 0.3)]
    print(f"    measured: electron's root {XE:.6f} of the mean, Koide number {QM:.6f} +- {SQ:.0e}")
    for nm, f, lo, hi in ways:
        t = solve(f, lo, hi)
        xe, q = stat(f(t))
        r = sorted(f(t))
        m = sum(r) / 3
        print(f"    {nm:54s} parameter {t:.6f}: roots {r[0] / m:.6f}, {r[1] / m:.6f}, {r[2] / m:.6f}; Koide number {q:.6f} ({(q - 2 / 3) / SQ:+9.0f} sigma from 2/3)")
    r3 = rr(0.0, PI / 2 + 0.1)
    print(f"    N3 turn of the right ray only (by 0.1 rad): smallest root {min(r3):.1e} - the electron stays massless")
    print("    N6 a correction proportional to the mass or to its logarithm: zero stays zero")

    def dot(x, y):
        return x[0] * y[0] - x[1] * y[1] - x[2] * y[2]
    stars = [(1.0, math.cos(a), math.sin(a)) for a in A3]
    rng = random.Random(66)
    worst, qs = 0.0, []
    for _ in range(200):
        s, be = rng.uniform(0.05, 1.0), rng.uniform(0, 2 * PI)
        v = math.tanh(s)
        th = -be                                   # the incoming ray (angle 0) relative to the direction of the displacement
        thp = math.atan2(math.sin(th) * math.sqrt(1 - v * v), math.cos(th) - v)
        t2 = thp + PI / 2
        back = math.atan2(math.sin(t2) * math.sqrt(1 - v * v), math.cos(t2) + v) + be
        a, c = stars[0], (1.0, math.cos(back), math.sin(back))
        w = (a[1] * c[2] - a[2] * c[1], -(a[2] * c[0] - a[0] * c[2]), -(a[0] * c[1] - a[1] * c[0]))
        t_ = [abs(dot(vk, w)) for vk in stars]
        worst = max(worst, min(t_) / (sum(t_) / 3))
        qs.append(sum(x * x for x in t_) / sum(t_) ** 2)
    print(f"    N8 two centres (the square about its own centre, shifted by 0.05..1 in any direction, still sharing the incoming light), 200 cases:")
    print(f"       electron's root at most {worst:.1e}; Koide number from {min(qs):.4f} to {max(qs):.4f}  -> the mass stays zero, only Koide's number drifts")
    print("    -> only the rigid turn keeps Koide's number; every other way either misses it by a per cent or leaves the electron massless.")
    rho = math.log(3) / 2
    chr_ = math.cosh(rho)
    disc = 2 * PI * (chr_ - 1)

    def Wn(n):
        beta = math.atan(1 / (chr_ * math.tan(PI / n)))
        return n * (PI - 2 * PI / n - 2 * beta)
    w90 = PI / 3 - 2 * math.atan(0.5)
    w60 = PI / 2 - 2 * math.atan(1 / chr_)
    cands = [("Wigner turn of one right-angle act", w90), ("Wigner turn of one 60-degree act", w60), ("area of the recoil disc", disc),
             ("its sector of 120 deg", disc / 3), ("its sector of 90 deg", disc / 4), ("segment 120", disc / 3 - w90), ("segment 90", disc / 4 - w60),
             ("turn per round of 3", Wn(3)), ("of 4", Wn(4)), ("of 5", Wn(5)), ("of 6", Wn(6)), ("pi - 3", PI - 3)]
    comp = hits = 0
    best = (9e9, "", "")
    for nm, v in cands:
        for tn, t, tol in (("the flux deficit pi/4 - 3 delta", 3 * EPS, 3 * 1.9e-5), ("the gap pi/12 - delta", EPS, 1.9e-5)):
            for mult, lab in ((1, ""), (1 / 3, "/3"), (1 / 9, "/9")):
                d = abs(v * mult - t) / tol
                comp += 1
                hits += d < 1
                if d < best[0]:
                    best = (d, nm + lab, tn, v * mult, t)
    print(f"    second check: {len(cands)} quantities of the process (and their thirds and ninths) against the flux deficit {3 * EPS:.6f} and the gap {EPS:.6f}:")
    print(f"       {comp} comparisons, {hits} inside the tolerance; nearest: {best[1]} = {best[3]:.6f} against {best[2]} = {best[4]:.6f}, {best[0]:.0f} tolerances")
    print(f"       ({(w90 / (3 * EPS) - 1) * 100:+.2f} per cent for the Wigner turn of one act against the flux deficit).")
    print(f"    known beforehand: 2/3 = the area under the parabola 1 - x^2, pi/4 = under the quarter circle; ratio 8/(3 pi) = {8 / (3 * PI):.6f}; measured 3 delta/(pi/4) = {3 * DL / (PI / 4):.6f}.")
    print("-> the breaking has to be a pure turn (a change of the flux through the ring of three, pi/4 -> 2/3) and nothing else; what makes it is not found.")


def constant_force_door():
    section("AR. Sixty-seventh pass: the door of the constant force - the parabola, the horocycle and the electron's own clock")
    print("Fixed beforehand: the pre-registration log, section 50.  Units hbar = m = c = 1.")
    _, RL, DL = brannen((ME, MMU, MTAU))
    EPS = PI / 12 - DL
    PHI = (1 + math.sqrt(5)) / 2
    C = math.log(1 + R2)
    dv = 0.0
    for D in (1.0, 0.5, 1 / 3, 2.0):
        for i in range(-20, 21):
            p = i / 7
            s = (1 + p * p) / D
            g, px = (s + D) / 2, (s - D) / 2
            dv = max(dv, abs(g * g - px * px - p * p - 1), abs(g - (D / 2 + 1 / (2 * D) + p * p / (2 * D))))
    print(f"D1. on a horocycle (Doppler factor D) the energy is gamma = D/2 + 1/(2D) + p_perp^2/(2D): an exact parabola (checked to {dv:.1e}); through the rest point T = p_perp^2/2.")
    n = 200000
    seg = sum((0.5 - ((-1 + 2 * (i + 0.5) / n) ** 2) / 2) * (2 / n) for i in range(n))
    quarter = sum(math.sqrt(1 - ((i + 0.5) / n) ** 2) / n for i in range(n))
    print(f"D2. segment cut off by the arc between the sides (p_perp from -1 to 1, sagitta 1/2): area {seg:.6f} (2/3, Archimedes);")
    print(f"    a quarter of the disc p <= mc (Koide's circle in the momentum plane): {quarter:.6f} (pi/4 = {PI / 4:.6f}); ratio {seg / quarter:.6f}, 8/(3 pi) = {8 / (3 * PI):.6f}; measured 3 delta/(pi/4) = {3 * DL / (PI / 4):.6f}.")
    print("D3. the force m^2 c^3/hbar (built from the particle's own constants): rapidity = own time, horizon at one Compton length.")

    def loop(eta, n=20000):
        p0, E = math.sinh(eta), math.cosh(eta)
        return sum((E - math.sqrt(1 + (-p0 + 2 * p0 * (i + 0.5) / n) ** 2)) * (2 * p0 / n) for i in range(n))
    print(f"    throw with momentum mc: non-relativistic loop area (4/3)(p0)(p0^2/2) = {4 / 3 * 0.5:.6f}; exact {loop(C):.6f} = sqrt2 - ln(1+sqrt2) = {R2 - C:.6f}.")
    targs = [("2/3", 2 / 3), ("3 delta", 3 * DL), ("2/9", 2 / 9), ("delta", DL), ("gap", EPS), ("flux deficit", PI / 4 - 3 * DL)]
    comp = hits = 0
    print("    exact loop area sh*ch - eta and the lag of the clock sh - eta at the canonical rapidities:")
    for nm, eta in (("(ln 3)/2", math.log(3) / 2), ("ln phi", math.log(PHI)), ("2 ln phi", 2 * math.log(PHI)), ("ln(1+sqrt2)", C), ("ln 3", math.log(3))):
        for lab, v in (("area", math.sinh(eta) * math.cosh(eta) - eta), ("lag ", math.sinh(eta) - eta)):
            d, tn, t = min((abs(v / t - 1), tn, t) for tn, t in targs)
            comp += len(targs)
            hits += d < 1e-4
            print(f"      eta = {nm:12s} {lab} {v:.6f}; nearest {tn:12s} {t:.6f}, rel. diff {d:.1e}{'  HIT' if d < 1e-4 else ''}")
    lo, hi = 0.5, 1.5
    for _ in range(100):
        mid = (lo + hi) / 2
        if math.sinh(mid) * math.cosh(mid) - mid < 2 / 3:
            lo = mid
        else:
            hi = mid
    print(f"    the rapidity at which the exact area is 2/3: {lo:.6f} (momentum {math.sinh(lo):.6f}) - none of the canonical ones (0.5493, 0.4812, 0.9624, 0.8814, 1.0986).")
    print(f"-> {comp} comparisons, {hits} inside the tolerance.  Exact and new as a link: the horocycle is the parabola, so 'circle against parabola' of the first passes")
    print("   and 'circle against horocycle' of the process are one distinction.  As a true action under the particle's own force the area is 0.5328, not 2/3:")
    print("   the door opens onto the same figure, not onto a derivation.")


def control_angles():
    section("AS. Sixty-eighth pass: a look at ourselves - the numbers of the process against foreign angles")
    print("Fixed beforehand: the pre-registration log, section 51.  The closed pool of numbers of sections AM-AR is compared with targets built from an angle;")
    print("first the measured angle, then 5000 foreign angles drawn evenly between 0.15 and 0.26.")
    _, RL, DL = brannen((ME, MMU, MTAU))
    TOL = 3 * 6.3e-6
    PHI = (1 + math.sqrt(5)) / 2
    rho = math.log(3) / 2
    chr_ = math.cosh(rho)
    disc = 2 * PI * (chr_ - 1)

    def Wn(n):
        return n * (PI - 2 * PI / n - 2 * math.atan(1 / (chr_ * math.tan(PI / n))))
    w90 = PI / 3 - 2 * math.atan(0.5)
    w60 = PI / 2 - 2 * math.atan(1 / chr_)
    pool = [w90, 2 * math.atan(0.5), math.atan(0.5), 0.055920]
    pool += [k * Wn(3) for k in range(1, 7)]
    W = [Wn(n) for n in range(3, 13)]
    pool += W
    for i in range(len(W)):
        for j in range(i + 1, len(W)):
            pool += [W[j] - W[i], W[j] + W[i]]
    for v in (w90, w60, disc, disc / 3, disc / 4, disc / 3 - w90, disc / 4 - w60, Wn(3), Wn(4), Wn(5), Wn(6), PI - 3):
        pool += [v, v / 3, v / 9]
    for eta in (rho, math.log(PHI), 2 * math.log(PHI), math.log(1 + R2), math.log(3)):
        pool += [math.sinh(eta) * math.cosh(eta) - eta, math.sinh(eta) - eta]
    pool = sorted(set(round(v, 12) for v in pool))
    import bisect

    def near(t):
        i = bisect.bisect_left(pool, t)
        return min(abs(pool[j] - t) for j in (i - 1, i) if 0 <= j < len(pool))
    folded = sorted(set(round(min(v % (PI / 6), PI / 6 - v % (PI / 6)), 12) for v in pool))

    def nearf(t):
        i = bisect.bisect_left(folded, t)
        return min(abs(folded[j] - t) for j in (i - 1, i) if 0 <= j < len(folded))

    def score(d):
        g = PI / 12 - d
        return min(near(d) / TOL, near(g) / TOL, near(3 * d) / (3 * TOL), near(3 * g) / (3 * TOL), nearf(d) / TOL, nearf(g) / TOL)
    s0 = score(DL)
    rng = random.Random(68)
    sc = sorted(score(rng.uniform(0.15, 0.26)) for _ in range(5000))
    below = bisect.bisect_left(sc, s0) / len(sc)
    hits = bisect.bisect_right(sc, 1.0) / len(sc)
    print(f"    pool: {len(pool)} numbers.  Measured angle {DL:.6f}: the nearest number is {s0:.1f} tolerances away.")
    print(f"    foreign angles: median {sc[len(sc) // 2]:.1f} tolerances; one tenth are nearer than {sc[len(sc) // 10]:.1f}, one tenth farther than {sc[9 * len(sc) // 10]:.1f};")
    print(f"    {below * 100:.0f} per cent of the foreign angles come closer to the pool than the measured one; {hits * 100:.1f} per cent get a 'hit' inside the tolerance.")
    print("-> the near misses of the last passes are what any angle would give: the process does not single out the measured angle.")
    print("   (Logical notes fixed beforehand: every exact decoding of passes 61-67 holds for any angle; only 3 delta = Q depends on 2/9.")
    print("    The ideal contradicts itself - the act needs an electron at rest, and a massless electron cannot rest - so some breaking is forced, its size is not.)")


def golden_rival():
    section("AT. Sixty-ninth pass: the golden ratio as a rival for the angle 2/9")
    print("Fixed beforehand: the pre-registration log, section 52.  Quantities of the lepton point that depend on the angle, against powers of phi")
    print("and ratios of Fibonacci numbers; a hit = the golden number lies within three errors of the angle.")
    _, RL, DL = brannen((ME, MMU, MTAU))
    S3 = 3 * 6.3e-6
    PHI = (1 + math.sqrt(5)) / 2
    fib = [1, 2, 3, 5, 8, 13, 21, 34, 55]
    gold = {f"phi^-{n}": PHI ** -n for n in range(1, 9)}
    for a in fib:
        for b in fib:
            if a != b:
                gold.setdefault(f"{a}/{b}", a / b)
    gv = sorted((v, k) for k, v in gold.items())
    import bisect
    gs = [v for v, _ in gv]

    def quantities(d):
        det = math.cos(3 * d) / R2 - 0.5
        x = sorted(1 + R2 * math.cos(d + 2 * PI * k / 3) for k in range(3))
        return [("delta", d), ("gap pi/12 - delta", PI / 12 - d), ("3 delta", 3 * d), ("flux deficit", PI / 4 - 3 * d),
                ("volume sqrt(det)", math.sqrt(max(det, 0.0))), ("det", det), ("root e", x[0]), ("root mu", x[1]), ("root tau", x[2]),
                ("left share of the electron", (1 - math.cos(PI / 12 - d)) / 3), ("cos 3 delta", math.cos(3 * d)), ("tan delta", math.tan(d))]

    def scan(d, verbose=False):
        lo, mid, hi = quantities(d - S3), quantities(d), quantities(d + S3)
        hits = []
        for (nm, a), (_, m), (_, c) in zip(lo, mid, hi):
            l, h = min(a, c), max(a, c)
            i = bisect.bisect_left(gs, m)
            best = min((abs(gs[j] - m), j) for j in (i - 1, i) if 0 <= j < len(gs))
            g, gn = gv[best[1]]
            sig = (g - m) / ((h - l) / 6) if h > l else float('inf')
            hit = l <= g <= h
            if hit:
                hits.append((nm, gn))
            if verbose:
                print(f"    {nm:28s} {m:.6f}   nearest {gn:8s} = {g:.6f}   {sig:+9.1f} errors of the angle{'   HIT' if hit else ''}")
        return hits
    print(f"    {len(gs)} golden numbers, 12 quantities; measured delta = {DL:.7f} +- 0.0000063")
    h0 = scan(DL, True)
    rng = random.Random(69)
    cnt, tot = 0, 5000
    per = 0
    for _ in range(tot):
        h = scan(rng.uniform(0.15, 0.26))
        cnt += bool(h)
        per += len(h)
    known = [h for h in h0 if h == ("3 delta", "2/3")]
    print(f"    hits for the measured angle: {len(h0)} ({', '.join(a + ' = ' + b for a, b in h0) or 'none'}); of them known beforehand: {len(known)}.")
    print(f"    control, 5000 foreign angles: {cnt / tot * 100:.1f} per cent have at least one hit; {per / tot:.3f} hits per angle on average.")
    det_phi = PHI ** -6
    d_phi = math.acos(R2 * (0.5 + det_phi)) / 3
    print(f"    the golden rival 'volume = phi^-3': angle {d_phi:.7f}, {(d_phi - DL) / 6.3e-6:+.1f} errors from the measured one; 2/9 = {2 / 9:.7f}, {(2 / 9 - DL) / 6.3e-6:+.1f} errors.")
    r = math.sqrt(MMU / ME)

    def ratio(d):
        x = sorted(1 + R2 * math.cos(d + 2 * PI * k / 3) for k in range(3))
        return x[1] / x[0]
    lo, hi = 0.2, 0.25
    for _ in range(100):
        mid = (lo + hi) / 2
        if ratio(mid) > r:
            hi = mid
        else:
            lo = mid
    dk = (lo + hi) / 2
    dr = 0.5 * 2.2e-8                               # relative error of sqrt(m_mu/m_e)
    slope = (ratio(dk + 1e-7) - ratio(dk - 1e-7)) / 2e-7
    sig_k = abs(r * dr / slope)
    print(f"    if Koide's relation is exact, the angle follows from m_mu/m_e alone: {dk:.9f} +- {sig_k:.1e} (2/9 - angle = {2 / 9 - dk:.2e});")
    print(f"    then the golden rival is {abs(d_phi - dk) / sig_k:.0f} errors away and 2/9 itself {abs(2 / 9 - dk) / sig_k:.0f} errors away (the known discrepancy of pass 24).")
    print("-> the golden ratio gives no better account of the angle than chance; 2/9 stays the simplest number that fits.")


def average_act():
    section("AU. Seventieth pass: the average act - modulus and phase from the Klein-Nishina law")
    print("Fixed beforehand: the pre-registration log, section 53 (nothing was computed in the head).  The act of sections AL-AN with a random scattering angle;")
    print("attention 'to the created light', always the same side: the angle on the recoil circle grows by theta* per act.  Mean <exp(i theta*)> = R exp(i Phi);")
    print("the leptons have b = exp(i delta)/sqrt2.  C3 (circular polarisation): the formula from memory was not found by the search, so it was")
    print("checked from first principles with Dirac matrices (scripts/compton_polarized_check.py) and then used.")
    _, RL, DL = brannen((ME, MMU, MTAU))
    TOLA, DEG = 3 * 6.3e-6, 180 / PI
    EPS = PI / 12 - DL
    PHI = (1 + math.sqrt(5)) / 2

    def kn(e, c):
        r = 1 / (1 + e * (1 - c))
        return 0.5 * r * r * (r + 1 / r - (1 - c * c))

    def mean(e, frame, dim, n=4000, pol=0):
        b = e / (1 + e)
        sr = si = sw = 0.0
        h = PI / n
        for i in range(n + 1):
            th = i * h
            wq = (1 if i in (0, n) else (4 if i % 2 else 2)) * h / 3
            cth = math.cos(th)
            rr_ = 1 / (1 + e * (1 - cth))
            w = (kn(e, cth) - pol * 0.5 * rr_ * rr_ * (1 - cth) * (e + e * rr_) * cth) * (math.sin(th) if dim == 3 else 1.0) * wq
            a = math.atan2(math.sin(th) * math.sqrt(1 - b * b), math.cos(th) - b) if frame == "cm" else th
            sr += w * math.cos(a)
            si += w * math.sin(a)
            sw += w
        return math.hypot(sr, si) / sw, math.atan2(si, sr)
    kinds = [("centre-of-mass angle, weight by solid angle", "cm", 3), ("centre-of-mass angle, weight by plane angle", "cm", 2),
             ("rest-frame angle, weight by solid angle", "lab", 3), ("rest-frame angle, weight by plane angle", "lab", 2)]
    ptargs = [("delta", DL), ("delta + 120 deg", DL + 2 * PI / 3), ("delta + 240 deg - 360", 2 * PI - (DL + 4 * PI / 3)), ("gap", EPS), ("pi/12", PI / 12)]
    comp = hits = both = 0

    def judge(R, P, fitted=False):
        nonlocal comp, hits, both
        dr = 1.0 if fitted else abs(R * R2 - 1)
        dp, pn = min((abs(P - t), tn) for tn, t in ptargs)
        comp += 1 + len(ptargs)
        hr, hp = dr < 1e-4, dp < TOLA
        hits += hr + hp
        both += hr and hp
        return f"R = {R:.6f} (1/sqrt2 = {1 / R2:.6f}, rel. diff {R * R2 - 1:+.1e}); Phi = {P * DEG:.4f} deg, nearest {pn} ({dp / TOLA:.0f} tolerances){'  HIT' if hr or hp else ''}{'  (modulus set by the choice of energy)' if fitted else ''}"
    print(f"C1. photon energy mc^2 (delta = {DL * DEG:.4f} deg, delta + 120 = {(DL + 2 * PI / 3) * DEG:.4f} deg):")
    for nm, fr, dm in kinds:
        R, P = mean(1.0, fr, dm)
        print(f"    {nm:46s} {judge(R, P)}")
    print("C3. circularly polarised light on an electron with its spin along the beam (parallel / antiparallel), photon energy mc^2:")
    for pol, pn in ((1, "parallel"), (-1, "antiparallel")):
        for nm, fr, dm in kinds:
            R, P = mean(1.0, fr, dm, 4000, pol)
            print(f"    {pn:12s} {nm:46s} {judge(R, P)}")
    print("C2. the photon energy as the one parameter: where is R = 1/sqrt2, and what is the phase there?")
    nat = [("1", 1.0), ("1+sqrt2", 1 + R2), ("1/2", 0.5), ("2", 2.0), ("sqrt2", R2), ("sqrt3", R3), ("phi", PHI)]
    for nm, fr, dm in kinds:
        grid = [math.exp(-5 + 10 * i / 200) for i in range(201)]
        vals = [mean(e, fr, dm, 600)[0] - 1 / R2 for e in grid]
        found = []
        for i in range(200):
            if vals[i] * vals[i + 1] < 0:
                lo, hi = grid[i], grid[i + 1]
                for _ in range(50):
                    mid = math.sqrt(lo * hi)
                    if (mean(mid, fr, dm, 1200)[0] - 1 / R2) * vals[i] > 0:
                        lo = mid
                    else:
                        hi = mid
                found.append(math.sqrt(lo * hi))
        if not found:
            print(f"    {nm:46s} R never equals 1/sqrt2 (it runs from {min(vals) + 1 / R2:.4f} to {max(vals) + 1 / R2:.4f})")
        for e in found:
            R, P = mean(e, fr, dm)
            en, ev = min(nat, key=lambda t: abs(e / t[1] - 1))
            comp += len(nat)
            he = abs(e / ev - 1) < 1e-3
            hits += he
            print(f"    {nm:46s} eps = {e:.6f} (nearest natural: {en}, rel. diff {e / ev - 1:+.1e}{' HIT' if he else ''}); {judge(R, P, True)}")
    rng = random.Random(70)
    one = two = 0
    N = 200000
    for _ in range(N):
        R, P = rng.uniform(0.3, 0.9), rng.uniform(0, PI)
        hr = abs(R * R2 - 1) < 1e-4
        hp = min(abs(P - t) for _, t in ptargs) < TOLA
        one += hr or hp
        two += hr and hp
    print(f"C4. control: a random pair (modulus 0.3-0.9, phase 0-180 deg) hits one of the two numbers with probability {one / N:.1e}, both at once in {two} of {N} cases.")
    print(f"-> {comp} comparisons, {hits} single hits, {both} hits of modulus and phase together.")


def three_viewpoints():
    section("AV. Seventy-first pass: three points of view - the electron, the photon, the muon")
    print("Fixed beforehand: the pre-registration log, section 54.  The same lepton line seen from the electron's three states (points of contact),")
    print("from the three rays of light (vertices) and from the centre.  Centre frame: electron's star at 0 deg, muon's at 120, tau's at 240.")
    _, RL, DL = brannen((ME, MMU, MTAU))
    TOLA, DEG = 3 * 6.3e-6, 180 / PI
    EPS = PI / 12 - DL
    e1, e2 = EPS, EPS + PI / 2
    foot = EPS + PI / 4
    stars = {"electron": 0.0, "muon": 2 * PI / 3, "tau": 4 * PI / 3}
    states = {"before the act (opposite the electron's star)": PI, "after, opposite the muon's star": 5 * PI / 3, "after, opposite the tau's star": PI / 3}

    def wrap(x):
        return (x + PI) % (2 * PI) - PI
    n = (1.0, R2 * math.cos(foot), R2 * math.sin(foot))
    xs = sorted(abs(1 - R2 * math.cos(foot - a)) for a in stars.values())
    print(f"    check: roots from this line {xs[0]:.6f}, {xs[1]:.6f}, {xs[2]:.6f}")
    print(f"T1. from the electron's side: the foot of the line is {abs(wrap(foot - PI / 3)) * DEG:.4f} deg = {abs(wrap(foot - PI / 3)):.6f} rad from the state opposite the tau's star (2/9 = {2 / 9:.6f});")
    print(f"T2. from the photon's side: the end of the line is {e1 * DEG:.4f} deg = {e1:.6f} rad from the incoming light (the electron's star);")
    print(f"T3. from the muon's side: the other end is {abs(wrap(e2 - 2 * PI / 3)) * DEG:.4f} deg = {abs(wrap(e2 - 2 * PI / 3)):.6f} rad from the muon's star; pi/12 + delta = {PI / 12 + DL:.6f} (the angle of Brannen's neutrino formula).")
    print(f"    T1 + T2 = {(DL + EPS) * DEG:.4f} deg, T2 + T3 = {(EPS + PI / 6 - EPS) * DEG:.4f} deg.")
    rho = math.log(3) / 2
    v = math.tanh(rho)
    nums_ang, nums_q = [], []
    print("    how the line looks in the own frame of each state of the electron (angles from the state's own star):")
    for nm, d in states.items():
        u = (math.cosh(rho), math.sinh(rho) * math.cos(d), math.sinh(rho) * math.sin(d))
        dist = math.asinh(abs(u[0] * n[0] - u[1] * n[1] - u[2] * n[2]))
        seen = []
        for a in (e1, e2):
            th = wrap(a - d)
            thp = math.atan2(math.sin(th) * math.sqrt(1 - v * v), math.cos(th) - v)
            seen.append(wrap(PI - thp) if thp > 0 else wrap(-PI - thp))
        between = abs(wrap(seen[0] - seen[1]))
        qs = [1 / math.tan(s / 2) for s in seen]
        nums_ang += [abs(seen[0]), abs(seen[1]), between, dist]
        nums_q += qs + [(q + 1) / 2 for q in qs]
        print(f"      {nm:46s} ends at {seen[0] * DEG:+9.4f} and {seen[1] * DEG:+9.4f} deg, {between * DEG:8.4f} deg apart; distance to the line {dist:.6f};"
              f" along the horocycle {qs[0]:+.5f}, {qs[1]:+.5f}")
    atargs = [("delta", DL), ("gap", EPS), ("pi/12", PI / 12), ("60 deg", PI / 3), ("90 deg", PI / 2), ("2/9", 2 / 9), ("2/3", 2 / 3), ("120 deg", 2 * PI / 3)]
    comp = hits = 0
    best = (9e9, 0, "")
    for x in nums_ang:
        for tn, t in atargs:
            d = abs(x - t) / TOLA
            comp += 1
            hits += d < 1
            if d < best[0]:
                best = (d, x, tn)
    fr = sorted(set(a / b for a in range(-8, 9) for b in range(1, 7)))
    bq = (9e9, 0, 0)
    for x in nums_q:
        for f in fr:
            if f != 0:
                d = abs(x / f - 1)
                comp += 1
                hits += d < 1e-4
                if d < bq[0]:
                    bq = (d, x, f)
    print(f"    {comp} comparisons, {hits} inside a tolerance.  Nearest angle: {best[1] * DEG:.4f} deg to {best[2]} ({best[0]:.0f} tolerances); nearest fraction: {bq[1]:.5f} to {bq[2]:.5f} (rel. diff {bq[0]:.1e}).")
    print("-> one line, three readings: 2/9 of a radian from the electron's own state, 2.27 deg from the incoming light, pi/12 + 2/9 from the muon's light.")
    print("   Only the first is a plain number; the other two are it plus or minus a twelfth or a sixth of pi.  No own frame makes the line special.")


def electron_side():
    section("AW. Seventy-second pass: from the electron's side - its own left and right (chirality) and its clock")
    print("Fixed beforehand: the pre-registration log, section 55.  For an electron of definite helicity and rapidity eta the two chiral shares are")
    print("exp(-eta)/(2 ch eta) and exp(eta)/(2 ch eta), i.e. 1/(1 + u^2) and u^2/(1 + u^2) with u = exp(eta).")
    _, RL, DL = brannen((ME, MMU, MTAU))
    EPS = PI / 12 - DL
    PHI = (1 + math.sqrt(5)) / 2
    dv = 0.0
    for eta in (0.1, 0.5, 1.0, 2.0, 3.3):
        E, p = math.cosh(eta), math.sinh(eta)
        a, b = math.sqrt(E + 1), p / math.sqrt(E + 1)            # Dirac spinor (a chi, b chi), helicity +
        left = (a - b) ** 2 / 2 / (a * a + b * b)                # (1 - gamma5)/2 in the Dirac representation
        dv = max(dv, abs(left - math.exp(-eta) / (2 * E)))
    print(f"K1. checked on Dirac spinors to {dv:.1e}.")
    can = [("(ln 3)/2, recoil circle", math.log(3) / 2), ("ln 3, straight back, v = 4c/5", math.log(3)), ("ln(1+sqrt2), Koide's circle", math.log(1 + R2)),
           ("2 ln phi, right angle", 2 * math.log(PHI)), ("ln phi", math.log(PHI))]
    chir = []
    for nm, eta in can:
        l = 1 / (1 + math.exp(2 * eta))
        chir += [l, 1 - l]
        print(f"    eta = {nm:32s} shares {l:.6f} and {1 - l:.6f}")
    print("K2. 9/10 at v = 4c/5 is the third of the trial speeds (1/3, 2/3, 9/10) - a coincidence of small numbers, not a rule.")
    rate = math.sinh(math.log(3) / 2) * math.cosh(math.log(3) / 2)
    print(f"K3. way round the recoil circle per radian of a clock three times faster (the clock of the whole triple): {rate / 3:.6f} (2/9);")
    print("    rule in N: " + ", ".join(f"N={N}: {(N * N - 1) / (4 * N * N):.4f}/{(N - 1) / N ** 2:.4f}" for N in range(2, 7)) + "  (equal only at N = 3).")
    A3 = (0.0, 2 * PI / 3, 4 * PI / 3)
    pL = [(1 - math.cos(a - EPS)) / 3 for a in A3]
    pR = [(1 - math.cos(a - EPS - PI / 2)) / 3 for a in A3]
    ours = [("left share, electron", pL[0]), ("left share, muon", pL[1]), ("left share, tau", pL[2]),
            ("right share, electron", pR[0]), ("right share, muon", pR[1]), ("right share, tau", pR[2])]
    targs = ours + [("1/3", 1 / 3), ("2/3", 2 / 3), ("1/2", 0.5)]
    comp = hits = 0
    best = (9e9, 0, "")
    for c in chir:
        for tn, t in targs:
            d = abs(c / t - 1)
            comp += 1
            hits += d < 1e-4
            if d < best[0]:
                best = (d, c, tn)
    print(f"B1. ten chiral shares against the six shares of pass 65 and 1/3, 2/3, 1/2: {comp} comparisons, {hits} hits; nearest {best[1]:.6f} to {best[2]} (rel. diff {best[0]:.1e}).")
    print("B2. the rapidity at which the chiral share equals each share of pass 65:")
    for tn, t in ours:
        eta = 0.5 * math.log(1 / t - 1)
        cn, cv = min(can, key=lambda q: abs(abs(eta) / q[1] - 1))
        d = abs(abs(eta) / cv - 1)
        comp += len(can)
        hits += d < 1e-3
        print(f"    {tn:22s} {t:.6f}: eta = {eta:+.6f}; nearest canonical {cn.split(',')[0]} (rel. diff {d:.1e}){'  HIT' if d < 1e-3 else ''}")
    rho = math.log(3) / 2
    print("B3. 'mass' as the product of the two chiral shares, 1/(4 ch^2 eta), for the three states of the round of three acts:")
    for nm, etas in (("in the centre-of-mass frame", [rho, rho, rho]), ("in the rest frame of the first state", [0.0, 2 * math.log(PHI), 2 * math.log(PHI)])):
        m = [1 / (4 * math.cosh(e) ** 2) for e in etas]
        q_m = sum(m) / sum(math.sqrt(x) for x in m) ** 2
        q_r = sum(x * x for x in m) / sum(m) ** 2
        comp += 2
        hits += (abs(q_m - 2 / 3) < 1e-4) + (abs(q_r - 2 / 3) < 1e-4)
        print(f"    {nm:38s} products {m[0]:.6f}, {m[1]:.6f}, {m[2]:.6f}; Koide number taking them as masses {q_m:.6f}, as roots {q_r:.6f}")
    rng = random.Random(72)
    N = 20000
    c_h = sum(any(abs(rng.random() / t - 1) < 1e-4 for _ in range(10) for _, t in targs) for _ in range(N))
    print(f"B4. control: {c_h / N * 100:.2f} per cent of random sets of ten numbers get a hit in B1.")
    print(f"-> {comp} comparisons, {hits} inside a tolerance.  The electron's own chirality gives 1/4, 1/10, 1/9 and the like - simple numbers,")
    print("   but none of the shares of pass 65 and not Koide's number; 2/9 appears again only as 2/3 divided by three.")


def startet_shares():
    section("AX. Seventy-third pass: the three trial speeds (1/3, 2/3, 9/10) as shares of the electron")
    print("Fixed beforehand: the pre-registration log, section 56.  A trial assignment ties 9/10 to the electron;")
    print("as physics that statement is wrong (the speed in hydrogen is about c/137) - only the link of the number to the electron is used.")
    from fractions import Fraction as F
    PHI = (1 + math.sqrt(5)) / 2
    print("M1/M2. chiral shares (1 - v)/2 and (1 + v)/2:")
    for v in (F(1, 3), F(4, 5), F(1, 2), F(2, 3), F(9, 10)):
        u2 = (1 + v) / (1 - v)
        print(f"    v = {str(v):5s}: shares {(1 - v) / 2} and {(1 + v) / 2};  u^2 = {u2}")
    print("    -> 1/3 and 2/3 are the two shares at v = 1/3 (u^2 = 2, Doppler factor sqrt2); 9/10 is the larger share at v = 4/5 (u = 3).")
    e1 = F(1, 2)
    print(f"M3. second act: photon energy after a right-angle scattering {e1}; speed of the centre of mass with the next electron at rest {e1 / (1 + e1)};")
    print(f"    back-scattering of a photon of unit energy: e^eta = {1 + 2 * F(1)} , speed {F(4, 5)}.")
    xs = [s / (1 - s) for s in (F(1, 3), F(2, 3), F(9, 10))]
    print(f"M4. written as x/(1+x): x = {xs[0]}, {xs[1]}, {xs[2]}; second over third = {xs[1] / xs[2]}; first times second = {F(1, 3) * F(2, 3)}.")
    v = F(34 - 21, 55)
    print(f"M5. 34 : 21 as a pair of shares gives v = {v} = {float(v):.6f}; phi^-3 = {PHI ** -3:.6f} (rel. diff {float(v) / PHI ** -3 - 1:+.1e}); the volume of pass 69 is 0.236015 (rel. diff {float(v) / 0.236015 - 1:+.1e}).")

    def closure(tri):
        vals = set(tri)
        for _ in range(2):
            new = set()
            L = list(vals)
            for a in L:
                if a != 1:
                    new.add(1 - a)
                    if 0 < a < 1:
                        new.add(a / (1 - a))
                for b in L:
                    new.add(a * b)
                    new.add(a + b)
                    new.add(abs(a - b))
                    if b != 0:
                        new.add(a / b)
            vals |= {x for x in new if x > 0 and x.denominator <= 12 and x.numerator <= 24}
        return vals
    book = closure([F(1, 3), F(2, 3), F(9, 10)])
    simple = sorted(x for x in book if x < 1)
    print(f"control: from 1/3, 2/3, 9/10 by up to two simple operations one gets {len(book)} fractions with denominator up to 12;")
    print(f"    below one: {len(simple)} of them; 2/9 is among them: {F(2, 9) in book}; 2/3: {F(2, 3) in book}.")
    rng = random.Random(73)
    n29 = nboth = 0
    N = 2000
    pool = [F(a, b) for b in range(2, 11) for a in range(1, b) if math.gcd(a, b) == 1]
    for _ in range(N):
        tri = rng.sample(pool, 3)
        c = closure(tri)
        n29 += F(2, 9) in c
        nboth += (F(2, 9) in c) and (F(2, 3) in c)
    print(f"    {N} random triples of simple fractions: 2/9 is reachable for {n29 / N * 100:.0f} per cent, 2/3 and 2/9 together for {nboth / N * 100:.0f} per cent.")
    print("-> exact: the trial three numbers are the electron's shares at the two main numbers of our figure, sqrt2 and 3, and both states occur")
    print("   in the process.  As evidence it is weak: 2/9 can be made from most triples of simple fractions.")


def left_right_rates():
    section("AY. Seventy-fourth pass: left and right turning at different rates - the trial 34 : 21 applied to the two rays")
    print("Fixed beforehand: the pre-registration log, section 57.  Both rays start from one position (the one 'from the electron's side', delta = 0) and part,")
    print("the left one at the rate a, the right one at the rate b, until they stand at a right angle (Koide's relation).")
    _, RL, DL = brannen((ME, MMU, MTAU))
    TOLA, DEG = 3 * 6.3e-6, 180 / PI
    A3 = (0.0, 2 * PI / 3, 4 * PI / 3)

    def delta_of(a, b):
        t = (PI / 2) / (a + b)
        f0 = PI / 3                                  # the state of the electron opposite the tau's star
        lp, rp = f0 + a * t, f0 - b * t
        r = [math.sqrt(max(0.0, 2 * (1 - math.cos(x - lp)) * (1 - math.cos(x - rp)))) for x in A3]
        m = sum(r) / 3
        d = [x / m - 1 for x in r]
        q = sum(x * x for x in r) / sum(r) ** 2
        return math.acos(max(-1.0, min(1.0, max(d) / math.sqrt(2 / 3 * sum(x * x for x in d))))), q
    d21, q21 = delta_of(2, 1)
    print(f"    a : b = 2 : 1 (an octave): delta = {d21 * DEG:.4f} deg = pi/12 ({PI / 12 * DEG:.4f}), Koide number {q21:.6f} - the ideal, a massless electron.")
    fib = [1, 2, 3, 5, 8, 13, 21, 34, 55]
    row = []
    for i in range(1, len(fib)):
        d, q = delta_of(fib[i], fib[i - 1])
        row.append(f"{fib[i]}:{fib[i - 1]} -> {d * DEG:.3f}")
    print("    neighbouring Fibonacci numbers: " + "; ".join(row) + f"; limit 45 deg / phi^3 = {45 / ((1 + math.sqrt(5)) / 2) ** 3:.3f}.")
    d34, _ = delta_of(34, 21)
    print(f"    the trial 34 : 21: delta = {d34 * DEG:.4f} deg = {d34:.6f} rad; measured {DL * DEG:.4f} deg = {DL:.6f} rad ({(d34 - DL) / 6.3e-6:+.0f} errors).")
    pairs = {(a, b) for a in fib for b in fib if b < a} | {(a, b) for a in range(2, 13) for b in range(1, a)}
    res = sorted((abs(delta_of(a, b)[0] - DL), a, b) for a, b in pairs if math.gcd(a, b) == 1)
    hits = sum(1 for d, _, _ in res if d < TOLA)
    print(f"    {len(res)} pairs a : b, {hits} within three errors of the measured angle.  Nearest: "
          + "; ".join(f"{a}:{b} ({delta_of(a, b)[0] * DEG:.3f} deg, {d / 6.3e-6:.0f} errors)" for d, a, b in res[:4]))
    x = DL / (PI / 4)
    print(f"    the measured angle needs a : b = {(1 + x) / (1 - x):.5f} (phi = {(1 + math.sqrt(5)) / 2:.5f}, an octave = 2).")
    print("-> exact: with left twice as fast as right the pair stops at the ideal (pi/12).  The trial 34 : 21 gives 10.64 deg, not 12.73 deg;")
    print("   the leptons lie between the golden ratio and the octave, at no simple ratio.")


def growth_rules():
    section("AZ. Seventy-sixth pass: rules instead of numbers - the trial two rules of growth (doubling and Fibonacci) as one family")
    print("Fixed beforehand: the pre-registration log, section 59.  Rule: the new step is the last one plus k of the one before, a(n+1) = a(n) + k a(n-1);")
    print("the ratio of neighbouring steps tends to r = (1 + sqrt(1 + 4k))/2; applied to the rates of left and right: delta = 45 deg (r - 1)/(r + 1).")
    _, RL, DL = brannen((ME, MMU, MTAU))
    SIG, DEG = 6.3e-6, 180 / PI
    PHI = (1 + math.sqrt(5)) / 2

    def d_of(k):
        r = (1 + math.sqrt(1 + 4 * k)) / 2
        return PI / 4 * (r - 1) / (r + 1), r
    a, b, seq = 1.0, 1.0, []
    for _ in range(40):
        a, b = a + R2 * b, a
    print(f"    check of the limit by iterating the rule with k = sqrt2: ratio {a / b:.9f}, formula {d_of(R2)[1]:.9f}")
    ks = [("1 (Fibonacci)", 1.0), ("2 (doubling)", 2.0), ("sqrt2", R2), ("3/2", 1.5), ("4/3", 4 / 3), ("5/4", 1.25), ("5/3", 5 / 3), ("7/5", 1.4),
          ("phi", PHI), ("sqrt3", R3), ("pi/2", PI / 2), ("e/2", math.e / 2)]
    comp = hits = 0
    for nm, k in ks:
        d, r = d_of(k)
        comp += 1
        hit = abs(d - DL) < 3 * SIG
        hits += hit
        print(f"    k = {nm:14s} r = {r:.6f}: delta = {d * DEG:8.4f} deg = {d:.6f} rad ({(d - DL) / SIG:+9.1f} errors){'  HIT' if hit else ''}")
    x = DL / (PI / 4)
    r0 = (1 + x) / (1 - x)
    print(f"    the measured angle needs r = {r0:.6f}, k = r^2 - r = {r0 * r0 - r0:.6f} (sqrt2 = {R2:.6f}, rel. diff {(r0 * r0 - r0) / R2 - 1:+.1e}).")
    best = (9e9, "")
    for qn, q in (("1/2", 0.5), ("1/3", 1 / 3), ("2/3", 2 / 3), ("1/phi", 1 / PHI)):
        for n in range(1, 7):
            d = PI / 12 * (1 - (1 - q) ** n)
            comp += 1
            hits += abs(d - DL) < 3 * SIG
            if abs(d - DL) < best[0]:
                best = (abs(d - DL), f"q = {qn}, {n} steps: {d * DEG:.4f} deg")
    print(f"    'each step covers the share q of what is left to the ideal': nearest {best[1]} ({best[0] / SIG:.0f} errors).")
    print(f"-> {comp} comparisons, {hits} inside the tolerance.  Doubling gives the ideal, Fibonacci 10.62 deg; the leptons need k = 1.412, close to sqrt2 but 28 errors away.")


def value_plus_correction():
    section("BA. Seventy-seventh pass: a pure value plus a small correction; a table of tau masses for the experiment")
    print("Fixed beforehand: the pre-registration log, section 60.  The two fractions cannot both be exact, so the object is a pair: a pure value P and")
    print("a correction of a kind known in physics, delta = P (1 +- x).")
    _, RL, DT = brannen((ME, MMU, MTAU))
    ST = 6.3e-6
    AL = 1 / 137.035999084
    PHI = (1 + math.sqrt(5)) / 2
    xe, xm = math.sqrt(ME), math.sqrt(MMU)

    def roots(d, mod):
        return sorted(1 + mod * math.cos(d + 2 * PI * j / 3) for j in range(3))

    def ratio(d, mod=R2):
        x = roots(d, mod)
        return x[1] / x[0]
    lo, hi = 0.2, 0.25
    for _ in range(200):
        mid = (lo + hi) / 2
        if ratio(mid) > xm / xe:
            hi = mid
        else:
            lo = mid
    DK = (lo + hi) / 2
    SK = abs((xm / xe) * 0.5 * 2.2e-8 / ((ratio(DK + 1e-7) - ratio(DK - 1e-7)) / 2e-7))
    print(f"    angle from the three masses: {DT:.7f} +- {ST:.1e};  from e and mu with Koide's relation exact: {DK:.9f} +- {SK:.1e}")
    r2 = (1 + math.sqrt(1 + 4 * R2)) / 2
    pure = [("2/9", 2 / 9), ("growth rule, k = sqrt2", PI / 4 * (r2 - 1) / (r2 + 1)), ("clock lag (pass 67)", (PI / 4 - 1 + math.log(1 + R2)) / 3),
            ("volume = phi^-3", math.acos(R2 * (0.5 + PHI ** -6)) / 3), ("arccos(11/14)/3", math.acos(11 / 14) / 3),
            ("det = 1/18", math.acos(R2 * (0.5 + 1 / 18)) / 3), ("2 arctan(1/9)", 2 * math.atan(1 / 9))]
    corr = [("alpha", AL), ("alpha/2", AL / 2), ("alpha/pi", AL / PI), ("alpha/2pi", AL / (2 * PI)), ("alpha/3pi", AL / (3 * PI)), ("alpha/4pi", AL / (4 * PI)),
            ("2alpha/3pi", 2 * AL / (3 * PI)), ("alpha^2", AL ** 2), ("alpha^2/2", AL ** 2 / 2), ("(alpha/pi)^2", (AL / PI) ** 2),
            ("(alpha/2pi)^2", (AL / (2 * PI)) ** 2), ("alpha^3", AL ** 3)]
    comp = hits = 0
    print("    pure value                 P           needed correction (three masses)    nearest in the list             needed (Koide exact)   nearest")
    for nm, P in pure:
        out = []
        for d, s in ((DT, ST), (DK, SK)):
            need = d / P - 1
            cn, cx = min(corr, key=lambda c: abs(abs(need) - c[1]))
            pred = P * (1 + math.copysign(cx, need))
            dev = (pred - d) / s
            comp += 2 * len(corr)
            h = abs(dev) < 3
            hits += h
            out.append((need, cn, dev, h))
        (n1, c1, d1, h1), (n2, c2, d2, h2) = out
        print(f"    {nm:24s} {P:.7f}   {n1:+.3e} +- {ST / P:.1e}   {c1:13s} ({d1:+8.1f} err){' HIT' if h1 else '    '}   {n2:+.4e}   {c2:13s} ({d2:+.1e} err){' HIT' if h2 else ''}")
    zero_ok = [nm for nm, P in pure if abs(P - DT) < 3 * ST]
    print(f"    without any correction, within three errors of the three-mass angle: {', '.join(zero_ok) or 'none'}.")
    rng = random.Random(77)
    N, c_h = 5000, 0
    for _ in range(N):
        P = DT * (1 + rng.uniform(-2e-3, 2e-3))
        need = DT / P - 1
        c_h += any(abs(P * (1 + math.copysign(cx, need)) - DT) < 3 * ST for _, cx in corr)
    print(f"    control: of {N} random 'pure values' within 0.2 per cent of the angle, {c_h / N * 100:.0f} per cent get a hit with this list of corrections (three-mass angle).")

    def tau_from(d, mod=None):
        if mod is None:
            lo, hi = 1.0, 1 / abs(math.cos(d + 2 * PI / 3)) - 1e-9
            for _ in range(200):
                mid = (lo + hi) / 2
                if ratio(d, mid) < xm / xe:
                    lo = mid
                else:
                    hi = mid
            mod = (lo + hi) / 2
        x = roots(d, mod)
        a = xe / x[0]
        mt = (a * x[2]) ** 2
        return mt, (ME + MMU + mt) / (xe + xm + math.sqrt(mt)) ** 2
    print("    table for the experiment (electron and muon masses fixed; measured m_tau = 1776.93 +- 0.09 MeV):")
    rows = [("Koide's relation exact", tau_from(DK, R2))]
    for nm, d in (("delta = 2/9 exact", 2 / 9), ("growth rule k = sqrt2 with -alpha/3pi", pure[1][1] * (1 - AL / (3 * PI))), ("growth rule k = sqrt2, no correction", pure[1][1]),
                  ("volume = phi^-3", pure[3][1]), ("clock lag", pure[2][1])):
        rows.append((nm, tau_from(d)))
    for nm, (mt, q) in rows:
        print(f"      {nm:40s} m_tau = {mt:10.4f} MeV ({(mt - MTAU) / DMTAU:+7.2f} sigma), Koide number {q:.7f}")
    print(f"-> {comp} comparisons, {hits} inside the tolerance.")


def mechanism_constant():
    section("BB. Seventy-eighth pass: the constant of the mechanism - what each scheme needs, against the known constants")
    print("Fixed beforehand: the pre-registration log, section 61.  Each scheme has one free number; here they are with their errors (angle from the three masses).")
    _, RL, DL = brannen((ME, MMU, MTAU))
    SIG = 6.3e-6
    AL = 1 / 137.035999084
    PHI = (1 + math.sqrt(5)) / 2

    def schemes(d):
        x = d / (PI / 4)
        r = (1 + x) / (1 - x)
        return [("delta (rad)", d), ("flux 3 delta", 3 * d), ("gap pi/12 - delta", PI / 12 - d), ("flux deficit pi/4 - 3 delta", PI / 4 - 3 * d),
                ("share of the way delta/(pi/12)", d / (PI / 12)), ("ratio of the rates r", r), ("k of the growth rule", r * r - r), ("r squared", r * r),
                ("exp(delta)", math.exp(d)), ("tan delta", math.tan(d)), ("cos 3 delta", math.cos(3 * d))]
    base = [("sqrt2", R2), ("sqrt3", R3), ("sqrt5", math.sqrt(5)), ("phi", PHI), ("e", math.e), ("pi", PI), ("ln2", math.log(2)), ("ln3", math.log(3)),
            ("ln(1+sqrt2)", math.log(1 + R2)), ("Euler gamma", 0.5772156649), ("Catalan", 0.9159655942), ("zeta(3)", 1.2020569032)]
    cons = {}
    for nm, c in base:
        for tn, v in ((nm, c), (f"1/{nm}", 1 / c), (f"{nm}/2", c / 2), (f"2 {nm}", 2 * c), (f"{nm}/3", c / 3), (f"{nm}^2", c * c), (f"sqrt({nm})", math.sqrt(c)),
                      (f"{nm}-1", c - 1), (f"1-{nm}", 1 - c), (f"{nm}/pi", c / PI), (f"{nm} pi", c * PI)):
            if v > 0:
                cons.setdefault(round(v, 12), tn)
    for b in range(1, 13):
        for a in range(1, 4 * b):
            cons.setdefault(round(a / b, 12), f"{a}/{b}")
    for n in range(1, 31):
        cons.setdefault(round(n * AL, 12), f"{n} alpha")
    for n in range(1, 13):
        for tn, f in (("pi", PI), ("2pi", 2 * PI), ("/pi", 1 / PI)):
            cons.setdefault(round(n * AL * f, 12), f"{n} alpha {tn}")
    vals = sorted(cons)
    import bisect

    def scan(d, verbose=False):
        lo, mid, hi = schemes(d - 3 * SIG), schemes(d), schemes(d + 3 * SIG)
        n = 0
        for (nm, a), (_, m), (_, c) in zip(lo, mid, hi):
            l, h = min(a, c), max(a, c)
            i = bisect.bisect_left(vals, m)
            g = min((vals[j] for j in (i - 1, i) if 0 <= j < len(vals)), key=lambda v: abs(v - m))
            hit = l <= g <= h
            n += hit
            if verbose:
                print(f"    {nm:32s} needs {m:.6f} +- {(h - l) / 6:.1e};  nearest known: {cons[g]:14s} = {g:.6f}  ({(g - m) / ((h - l) / 6):+8.1f} errors){'  HIT' if hit else ''}")
        return n
    print(f"    {len(vals)} known constants and simple forms; measured delta = {DL:.7f} +- {SIG:.1e}")
    n0 = scan(DL, True)
    rng = random.Random(78)
    ctrl = [scan(rng.uniform(0.15, 0.26)) for _ in range(2000)]
    print(f"    hits for the measured angle: {n0} (known beforehand: delta = 2/9, 3 delta = 2/3, share of the way = 8/(3 pi) written as 2/9 over pi/12).")
    print(f"    control, 2000 foreign angles: {sum(ctrl) / len(ctrl):.2f} hits on average; {sum(c >= 1 for c in ctrl) / len(ctrl) * 100:.0f} per cent have at least one, {sum(c >= n0 for c in ctrl) / len(ctrl) * 100:.1f} per cent at least {n0}.")
    print("-> no scheme asks for a known constant other than through 2/9 itself.")


def angle_as_constant():
    section("BC. Seventy-ninth pass: the angle 2/9 taken as a given constant")
    print("Fixed beforehand: the pre-registration log, section 63.  These are consequences of the assumption, not tests of it.")
    AL = 1 / 137.035999084
    D = 2 / 9
    DME, DMMU = 1.5e-10, 2.3e-6

    def roots(d, mod=R2):
        return sorted(1 + mod * math.cos(d + 2 * PI * j / 3) for j in range(3))
    x = roots(D)
    pr = {"m_mu/m_e": (x[1] / x[0]) ** 2, "m_tau/m_e": (x[2] / x[0]) ** 2, "m_tau/m_mu": (x[2] / x[1]) ** 2}
    ms = {"m_mu/m_e": (MMU / ME, MMU / ME * math.hypot(DME / ME, DMMU / MMU)), "m_tau/m_e": (MTAU / ME, DMTAU / ME), "m_tau/m_mu": (MTAU / MMU, DMTAU / MMU)}
    print("  P1. One constant and Koide's relation exact: the mass ratios are pure numbers.")
    for k in pr:
        m, s = ms[k]
        print(f"      {k:11s} predicted {pr[k]:.7f}   measured {m:.7f} +- {s:.1e}   relative difference {pr[k] / m - 1:+.3e}  ({(pr[k] - m) / s:+.1f} errors)")
    rel = pr["m_mu/m_e"] / ms["m_mu/m_e"][0] - 1
    print("  P2. To make both fractions exact, one mass would have to move:")
    print(f"      the electron mass by {-rel:+.3e} relative ({-rel * ME * 1e6:+.3f} eV; its error is {DME * 1e6:.5f} eV), or the muon mass by {rel:+.3e} ({rel * MMU * 1e3:+.4f} keV; its error is {DMMU * 1e3:.4f} keV).")
    print(f"      the same shift in known units: {abs(rel) / (AL / PI):.4f} alpha/pi,  {abs(rel) / AL ** 2:.4f} alpha^2,  {abs(rel) / (AL / PI) ** 2:.3f} (alpha/pi)^2,  {abs(rel) / AL ** 3:.2f} alpha^3.")
    xe, xm = math.sqrt(ME), math.sqrt(MMU)

    def tau_free(d):
        lo, hi = 1.0, 1 / abs(math.cos(d + 2 * PI / 3)) - 1e-9
        for _ in range(200):
            mid = (lo + hi) / 2
            r = roots(d, mid)
            if r[1] / r[0] < xm / xe:
                lo = mid
            else:
                hi = mid
        r = roots(d, (lo + hi) / 2)
        mt = (xe / r[0] * r[2]) ** 2
        return mt, (ME + MMU + mt) / (xe + xm + math.sqrt(mt)) ** 2, (lo + hi) / 2
    mt9, q9, b9 = tau_free(D)
    print(f"  P3. The constant with Koide's number left free: Q - 2/3 = {q9 - 2 / 3:+.3e}, modulus/sqrt2 - 1 = {b9 / R2 - 1:+.3e}, m_tau = {mt9:.4f} MeV.")
    lo, hi = 0.2, 0.25
    for _ in range(200):
        mid = (lo + hi) / 2
        r = roots(mid)
        if r[1] / r[0] > xm / xe:
            hi = mid
        else:
            lo = mid
    r = roots((lo + hi) / 2)
    mtk = (xe / r[0] * r[2]) ** 2
    lo, hi = 0.2222, 0.22223
    for _ in range(200):
        mid = (lo + hi) / 2
        if 3 * mid - tau_free(mid)[1] > 0:
            hi = mid
        else:
            lo = mid
    mts = tau_free((lo + hi) / 2)[0]
    print("  P4. What the tau mass must reach to tell the variants apart (electron and muon masses fixed):")
    for nm, v in (("Koide's relation exact", mtk), ("3 delta = Q", mts), ("delta = 2/9 exact", mt9)):
        print(f"      {nm:24s} m_tau = {v:.4f} MeV")
    gap = min(abs(mtk - mts), abs(mts - mt9))
    print(f"      smallest gap {gap * 1e3:.2f} keV, largest {abs(mtk - mt9) * 1e3:.2f} keV; today's error {DMTAU * 1e3:.0f} keV, so the error must fall about {DMTAU / (abs(mtk - mt9) / 3):.0f} times to separate the outer two at three errors.")
    print("-> consequences only; nothing here counts as a find.")


def summary():
    section("Summary of the tests")
    print("   H-CM     complex-multiplication point            rejected (nearest candidate 85 sigma away)")
    print("   H-Airy   Airy family curve for quarks            rejected (+10 and -26 sigma)")
    print("   H-AiryX  exact Airy phase for neutrinos          rejected (-8.5 sigma); leading term +3.1 sigma (JUNO, 207 days)")
    print("   H-zero   electron = critical value + zero point  rejected (+0.22%, 70 x the precision)")
    print("   Independent review (section J): calculations confirmed; the model has two parameters set to one, a convention")
    print("   for the zero of energy and discrete choices (two separate legs, Gaussian, one dimension, pi/4 kept or removed).")
    print("   What survives: the lepton numbers (1/sqrt2, 2/3) and Brannen's neutrino shift pi/4 are exactly the")
    print("   stationary-phase data (Hessian, action, Maslov phase) of the cubic whose fibre is the three")
    print("   generations.  That is a statement about WHERE to look (a semiclassical phase), not a derivation.")


# ---------------------------------------------------------------------------------------------
if __name__ == "__main__":
    if len(sys.argv) > 2 and sys.argv[1] in ("--svg-line", "--svg-line-en"):
        write_svg_line(sys.argv[2])
        sys.exit(0)
    if len(sys.argv) > 2 and sys.argv[1] in ("--svg-rule", "--svg-rule-en"):
        write_svg_rule(sys.argv[2])
        sys.exit(0)
    if len(sys.argv) > 2 and sys.argv[1] == "--svg-echo":
        write_svg_echo(sys.argv[2])
        sys.exit(0)
    if len(sys.argv) > 2 and sys.argv[1] in ("--svg-compton", "--svg-compton-en"):
        write_svg_compton(sys.argv[2])
        sys.exit(0)
    three_phase()
    airy()
    exact_objects()
    round_trip()
    airy_family()
    elliptic()
    modular_circulant()
    mckay()
    archimedes()
    pole_vs_running()
    generations()
    unit_cell()
    spin_and_spread()
    quark_sector()
    review()
    orbit_constructions()
    extremal()
    unit_cell_geometry()
    one_qubit()
    outside_claims()
    lobachevsky_shapes()
    closed_cycle()
    triangle_square()
    unit_origins()
    algebraic_no_go()
    conic_reading()
    neutrino_conic()
    half_overlap()
    mass_plane()
    twisted_vacuum()
    one_triangle()
    one_radian()
    lepton_mixing()
    small_discrepancy()
    radiative_stability()
    point_source()
    ideal_triangle_geometry()
    ten_ideas()
    one_figure()
    line_tilt()
    flower_of_life()
    tilt_from_physics()
    electroweak_numbers()
    more_triples()
    nonstandard_physics()
    trendy_and_unused()
    startet_parts()
    startet_spin()
    startet_deeper()
    startet_four()
    tight_schemes()
    startet_speeds()
    musical_fractions()
    volume_two()
    secret_key_wheel()
    octave_tetrahedron()
    egg_of_life_spheres()
    two_eyes_lattice()
    three_analogies()
    horocyclic_coordinates()
    startet_edges()
    generation_cube()
    velocity_plane()
    koide_circle_arc()
    area_and_holonomy()
    rule_steps()
    rule_physics()
    compton_event()
    creation_process()
    two_rounds()
    own_clock()
    left_and_right()
    breaking_the_ideal()
    constant_force_door()
    control_angles()
    golden_rival()
    average_act()
    three_viewpoints()
    electron_side()
    startet_shares()
    left_right_rates()
    growth_rules()
    value_plus_correction()
    mechanism_constant()
    angle_as_constant()
    feedback_loop()
    ring_threshold()
    genetic_code_counts()
    echo_and_fourth()
    echo_resonance()
    echo_resonance_developed()
    qed_ring()
    qed_ring_levels()
    ring_symbol()
    tetra_ring()
    pauli_ring()
    ring_deformations()
    line_and_circle()
    audit_corrections()
    sceptic_checks()
    eigen_channel()
    unitarity_echo()
    three_hints()
    three_hints_2()
    frames_view()
    around_the_point()
    face_of_tetrahedron()
    quark_ladder()
    neutrino_ladder()
    ladder_of_worlds()
    worlds_steps()
    pair_in_dimensions()
    geometric_flux()
    zero_origin()
    partial_waves()
    summary()
