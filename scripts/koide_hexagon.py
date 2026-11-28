#!/usr/bin/env python3
"""The Koide cone as a hyperbolic plane: hexagram, right-angled hexagon, reflection group.

Numbers and the figure for FHQM/KoideHexagon.lean and docs/KOIDE_HEXAGON.md.
Standard library only.

    python3 scripts/koide_hexagon.py            # checks, group, address of the lepton point
    python3 scripts/koide_hexagon.py --svg docs/koide_hexagon.svg

Coordinates: v = (x_e, x_mu, x_tau) = square roots of the masses.
Koide form:  K(v) = 4(xy + yz + zx) - (x^2 + y^2 + z^2);  Koide relation  <=>  K = 0.
"""
import argparse
import itertools
import math
import random
from collections import Counter, deque

M_E, M_MU, M_TAU, M_TAU_ERR = 0.51099895, 105.6583755, 1776.93, 0.09

# PDG 2024 masses in MeV with uncertainties (same values as scripts/relation_search.py)
MASSES = {"e": (0.51099895, 1.5e-10), "mu": (105.6583755, 2.3e-6), "tau": (1776.93, 0.09),
          "u": (2.16, 0.07), "d": (4.70, 0.07), "s": (93.5, 0.8),
          "c": (1273.0, 4.6), "b": (4183.0, 7.0), "t": (172570.0, 290.0),
          "W": (80369.2, 13.3), "Z": (91188.0, 2.0), "H": (125200.0, 110.0)}


# ---------------------------------------------------------------- form and reflections
def K(v):
    x, y, z = v
    return 4 * (x * y + y * z + z * x) - (x * x + y * y + z * z)


def B(v, w):
    return 2 * sum(v) * sum(w) - 3 * sum(a * b for a, b in zip(v, w))


def flip(k, v):
    """Reflection in the line 'root k = 0': change its sign, add 4x_k to the others."""
    xk = v[k]
    return tuple(-xk if i == k else v[i] + 4 * xk for i in range(3))


def jump(k, v):
    """Vieta jump: replace root k by the other solution of the Koide equation."""
    s = sum(v) - v[k]
    return tuple(4 * s - v[k] if i == k else v[i] for i in range(3))


NAMES = "e", "m", "t"
SIDES = [("R" + NAMES[k], (lambda v, k=k: v[k]), (lambda v, k=k: flip(k, v))) for k in range(3)] + \
        [("V" + NAMES[k], (lambda v, k=k: 2 * (sum(v) - v[k]) - v[k]), (lambda v, k=k: jump(k, v)))
         for k in range(3)]


def brannen(theta):
    """Point of the Koide circle, tau on the axis: (x_e, x_mu, x_tau)."""
    r2 = math.sqrt(2)
    return (1 + r2 * math.cos(theta + 2 * math.pi / 3), 1 + r2 * math.cos(theta + 4 * math.pi / 3),
            1 + r2 * math.cos(theta))


def address(xi, nsteps):
    """Sides of the tiling crossed by the ray from the centre (1,1,1) to the ideal point xi."""
    a = (1.0, 1.0, 1.0)
    seq, last = [], None
    for _ in range(nsteps):
        best = None
        for name, f, refl in SIDES:
            if name == last:
                continue
            fa, fx = f(a), f(xi)
            if fx < 0:
                t = -fa / fx
                if best is None or t < best[0]:
                    best = (t, name, refl)
        if best is None:
            break
        t, name, refl = best
        p = tuple(a[i] + t * xi[i] for i in range(3))
        a, xi = refl(p), refl(xi)
        m = max(abs(c) for c in a)
        a = tuple(c / m for c in a)
        m = max(abs(c) for c in xi)
        xi = tuple(c / m for c in xi)
        seq.append(name)
        last = name
    return seq


def is_periodic(seq, max_pre=2, max_period=3):
    for pre in range(max_pre + 1):
        tail = seq[pre:]
        for per in range(1, max_period + 1):
            if len(tail) >= 2 * per and all(tail[i] == tail[i % per] for i in range(len(tail))):
                return True
    return False


# ---------------------------------------------------------------- integer matrices
def mul(a, b):
    return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(3)) for j in range(3)) for i in range(3))


def det(a):
    return (a[0][0] * (a[1][1] * a[2][2] - a[1][2] * a[2][1])
            - a[0][1] * (a[1][0] * a[2][2] - a[1][2] * a[2][0])
            + a[0][2] * (a[1][0] * a[2][1] - a[1][1] * a[2][0]))


ID = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
RMAT = [((-1, 0, 0), (4, 1, 0), (4, 0, 1)), ((1, 4, 0), (0, -1, 0), (0, 4, 1)),
        ((1, 0, 4), (0, 1, 4), (0, 0, -1))]
VMAT = [tuple(zip(*m)) for m in RMAT]          # the jumps are the transposes of the flips
PERMS = [tuple(tuple(1 if p[i] == j else 0 for j in range(3)) for i in range(3))
         for p in itertools.permutations(range(3)) if p != (0, 1, 2)]


def words(gens, maxlen):
    seen = {ID: 0}
    queue = deque([ID])
    while queue:
        g = queue.popleft()
        if seen[g] >= maxlen:
            continue
        for h in gens:
            n = mul(g, h)
            if n not in seen:
                seen[n] = seen[g] + 1
                queue.append(n)
    return seen


def field_of_trace(tr3):
    """Eigenvalue of an orientation-preserving element with 3x3 trace tr3 = 1 + 2 cosh L."""
    c = (tr3 - 1) / 2
    if c <= 1:
        return None
    return c + math.sqrt(c * c - 1)


# ---------------------------------------------------------------- family and quadruples
def family_check():
    """K_n = 2 (sum x)^2 - n sum x^2: jumps x_k -> c (others) - x_k, flips, with c = 4/(n-2)."""
    from fractions import Fraction
    rnd = random.Random(3)
    res = []
    for n in (3, 4, 6):
        c = Fraction(4, n - 2)
        kn = lambda v: 2 * sum(v) ** 2 - n * sum(a * a for a in v)
        def jmp(k, v):
            s_ = sum(v) - v[k]
            return tuple(c * s_ - v[k] if i == k else v[i] for i in range(n))
        def flp(k, v):
            return tuple(-v[k] if i == k else v[i] + c * v[k] for i in range(n))
        for _ in range(50):
            v = tuple(Fraction(rnd.randint(-9, 9)) for _ in range(n))
            for k in range(n):
                assert kn(jmp(k, v)) == kn(v) and kn(flp(k, v)) == kn(v)
                for l in range(n):
                    if l != k:
                        assert flp(k, jmp(l, v)) == jmp(l, flp(k, v))
        res.append((n, c))
    return res


def q_ratio(ms):
    return sum(ms) / sum(math.sqrt(m) for m in ms) ** 2


def best_tuple(masses, size, target):
    """Closest value of Q to the target over all subsets of the given size."""
    best = None
    for combo in itertools.combinations(sorted(masses), size):
        q = q_ratio([masses[c] for c in combo])
        if best is None or abs(q - target) < abs(best[0] - target):
            best = (q, combo)
    return best


def random_masses(rnd, n, lo, hi):
    return {str(i): math.exp(rnd.uniform(math.log(lo), math.log(hi))) for i in range(n)}


def tuple_test(size, target, n_random=2000, seed=5):
    central = {k: v[0] for k, v in MASSES.items()}
    q, combo = best_tuple(central, size, target)
    # error of Q from the mass uncertainties (linear propagation)
    var = 0.0
    for c in combo:
        up = dict(central)
        up[c] = central[c] + MASSES[c][1]
        var += (q_ratio([up[x] for x in combo]) - q) ** 2
    rnd = random.Random(seed)
    lo, hi = min(central.values()), max(central.values())
    hits = 0
    for _ in range(n_random):
        qr, _ = best_tuple(random_masses(rnd, len(central), lo, hi), size, target)
        if abs(qr - target) <= abs(q - target):
            hits += 1
    return q, combo, math.sqrt(var), hits / n_random


# ---------------------------------------------------------------- mixing on the same stage
NUFIT = {"NuFIT 6.0, NO, without SK": (0.307, 0.02195, 0.00056, 0.561, 177.0),
         "NuFIT 6.0, NO, with SK": (0.308, 0.02215, 0.00057, 0.470, 212.0)}
TBM_COLUMNS = ((2 / 3, 1 / 6, 1 / 6), (1 / 3, 1 / 3, 1 / 3), (0.0, 1 / 2, 1 / 2))


def pmns_columns(s12, s13, s23, delta_deg):
    """Columns (|U_e i|^2, |U_mu i|^2, |U_tau i|^2) in the standard parametrization."""
    import cmath
    c12, c13, c23 = math.sqrt(1 - s12), math.sqrt(1 - s13), math.sqrt(1 - s23)
    a12, a13, a23 = math.sqrt(s12), math.sqrt(s13), math.sqrt(s23)
    e = cmath.exp(1j * math.radians(delta_deg))
    u = [[c12 * c13, a12 * c13, a13 / e],
         [-a12 * c23 - c12 * a23 * a13 * e, c12 * c23 - a12 * a23 * a13 * e, a23 * c13],
         [a12 * a23 - c12 * c23 * a13 * e, -c12 * a23 - a12 * c23 * a13 * e, c23 * c13]]
    return [tuple(abs(u[a][i]) ** 2 for a in range(3)) for i in range(3)]


def tbm_components(x):
    """Components of the vector x along nu1 = (2,-1,-1)/sqrt6, nu2 = (1,1,1)/sqrt3, nu3 = (0,-1,1)/sqrt2."""
    return ((2 * x[0] - x[1] - x[2]) / math.sqrt(6), sum(x) / math.sqrt(3),
            (x[2] - x[1]) / math.sqrt(2))


SPECIAL_ANGLES = {"pi/12": 15.0, "pi/10": 18.0, "pi/8": 22.5, "pi/9": 20.0, "pi/16": 11.25,
                  "2/9 rad": math.degrees(2 / 9), "arctan(1/sqrt2)/2": math.degrees(math.atan(1 / math.sqrt(2))) / 2,
                  "pi/24": 7.5, "pi/6": 30.0, "pi/14": 180 / 14}


def stage_report():
    print("\n8. Masses and mixing on one stage (basis where the charged leptons are diagonal)")
    x = [math.sqrt(m) for m in (M_E, M_MU, M_TAU)]
    norm = math.sqrt(sum(c * c for c in x))
    comp = tbm_components([c / norm for c in x])
    print("   components of the unit vector (sqrt m_e, sqrt m_mu, sqrt m_tau) along the tribimaximal")
    print(f"   neutrino states nu1, nu2, nu3: {comp[0]:+.6f}, {comp[1]:+.6f}, {comp[2]:+.6f}")
    print(f"   weights: {comp[0] ** 2:.6f}, {comp[1] ** 2:.6f}, {comp[2] ** 2:.6f}"
          "   (Koide: the middle one is 1/2; massless electron: 1/4, 1/2, 1/4)")
    print("   the three tribimaximal columns as points of the hexagon plane: (2/3,1/6,1/6) = midpoint")
    print("   of the side x_e = 2(x_mu+x_tau); (1/3,1/3,1/3) = centre; (0,1/2,1/2) = midpoint of x_e = 0")
    for name, (s12, s13, _, s23, d) in NUFIT.items():
        cols = pmns_columns(s12, s13, s23, d)
        print(f"   measured columns, {name}:")
        for i, c in enumerate(cols):
            print(f"      nu{i + 1}: ({c[0]:.4f}, {c[1]:.4f}, {c[2]:.4f})")

    print("\n9. A number to test (NOT a result, and not ours): rotation angle of the pattern TM1")
    print("   In TM1 |U_e3|^2 = sin^2(theta)/3, theta = rotation of nu2, nu3 away from tribimaximal.")
    print("   theta = pi/12 is the prediction of the S4 model of R. Krishnan, arXiv:1912.02451;")
    print("   pi/12 is also the angle at which the electron is massless on the Koide circle.")
    for name, (_, s13, err, _, _) in NUFIT.items():
        th = math.degrees(math.asin(math.sqrt(3 * s13)))
        dth = math.degrees(0.5 * 3 * err / math.sqrt(3 * s13 * (1 - 3 * s13)))
        print(f"   {name}: theta = {th:.3f} +- {dth:.3f} deg;  15 deg = pi/12 is {(15 - th) / dth:+.2f} sigma away")
    pred = (2 - math.sqrt(3)) / 12
    print(f"   if theta = pi/12 exactly: sin^2 theta13 = (2 - sqrt3)/12 = {pred:.6f},"
          f"  sin^2 theta12 = {1 - 2 / (3 * (1 - pred)):.5f}")
    th = math.degrees(math.asin(math.sqrt(3 * 0.02195)))
    obs = min(abs(th - v) for v in SPECIAL_ANGLES.values())
    rnd = random.Random(7)
    n, hit = 200000, 0
    for _ in range(n):
        t = rnd.uniform(0, 35)
        if min(abs(t - v) for v in SPECIAL_ANGLES.values()) <= obs:
            hit += 1
    print(f"   control: a random angle in [0, 35] deg lies this close ({obs:.2f} deg) to one of"
          f" {len(SPECIAL_ANGLES)} 'special' angles in {100 * hit / n:.1f} % of cases")

    print("\n10. Where the families sit relative to the Koide circle (Q = sum m / (sum sqrt m)^2)")
    fam = {"charged leptons (e, mu, tau)": ("e", "mu", "tau"), "down quarks (d, s, b)": ("d", "s", "b"),
           "up quarks (u, c, t)": ("u", "c", "t")}
    for name, keys in fam.items():
        ms = [MASSES[k][0] for k in keys]
        q = q_ratio(ms)
        var = 0.0
        for i, k in enumerate(keys):
            up = list(ms)
            up[i] += MASSES[k][1]
            var += (q_ratio(up) - q) ** 2
        where = "on the circle" if abs(q - 2 / 3) < 3 * math.sqrt(var) else ("outside" if q > 2 / 3 else "inside")
        print(f"   {name}: Q = {q:.5f} +- {math.sqrt(var):.5f}  -> {where}")
    m2, m3 = math.sqrt(7.49e-5), math.sqrt(2.513e-3)
    print(f"   neutrinos, normal ordering, positive roots: Q <= {q_ratio([0.0, m2, m3]):.3f}"
          " (lightest mass zero), tends to 1/3 for heavier ones  -> inside")
    print("   (quark masses are in different schemes and scales, so their Q is only indicative)")


# ---------------------------------------------------------------- report
def report():
    print("1. Checks")
    rnd = random.Random(0)
    for _ in range(200):
        v = tuple(rnd.randint(-9, 9) for _ in range(3))
        for k in range(3):
            assert K(flip(k, v)) == K(v) and flip(k, flip(k, v)) == v
            assert K(jump(k, v)) == K(v) and jump(k, jump(k, v)) == v
    verts = sorted(set(itertools.permutations((0, 1, 2))))
    assert all(K(v) == 3 for v in verts)
    ne, nm, ee, em = (-1, 2, 2), (2, -1, 2), (1, 0, 0), (0, 1, 0)
    print("   reflections preserve the form and are involutions: ok")
    print("   hexagon vertices = permutations of (0,1,2), all with K = 3: ok")
    print(f"   right angles: B(wall_e, line_m) = {B(ne, em)}")
    print(f"   cosh^2 between two walls       = {B(ne, nm) ** 2 / (B(ne, ne) * B(nm, nm)):.0f}"
          f"   -> d = ln(2+sqrt3) = {math.acosh(2):.6f}")
    print(f"   cosh^2 between opposite sides  = {B(ne, ee) ** 2 / (B(ne, ne) * B(ee, ee)):.0f}"
          f"   -> D = 2 ln(1+sqrt2) = {math.acosh(3):.6f}")
    c = (1, 1, 1)
    print(f"   centre to a wall: sinh = {abs(B(c, ne)) / math.sqrt(K(c) * -B(ne, ne)):.0f}"
          f"  -> exp(dist) = 1+sqrt2;  centre to a vertex: cosh = "
          f"{B(c, (0, 1, 2)) / math.sqrt(K(c) * 3):.6f} = sqrt3")

    print("\n2. Which numbers live in the group (orientation-preserving elements, word length <= 6)")
    for label, gens in (("six reflections", RMAT + VMAT),
                        ("six reflections + permutations of the roots", RMAT + VMAT + PERMS)):
        cnt = Counter()
        for g in words(gens, 6):
            if det(g) == 1:
                cnt[g[0][0] + g[1][1] + g[2][2]] += 1
        traces = [t for t in sorted(cnt) if t > 3][:8]
        print(f"   {label}:")
        for t in traces:
            lam = field_of_trace(t)
            print(f"      3x3 trace {t:4d}: stretch factor {lam:10.5f}   (SL2 trace^2 = {t + 1})")
    phi = (1 + math.sqrt(5)) / 2
    print(f"   for comparison: (2+sqrt3)^2 = {(2 + math.sqrt(3)) ** 2:.5f}, (1+sqrt2)^4 = "
          f"{(1 + math.sqrt(2)) ** 4:.5f}, phi^4 = {phi ** 4:.5f}, (2+sqrt3) = {2 + math.sqrt(3):.5f}")

    print("\n3. Address of the lepton point in the tiling (sides crossed on the way from the centre)")
    xe, xm, xt = (math.sqrt(m) for m in (M_E, M_MU, M_TAU))
    a = (xe + xm + xt) / 3
    s_, t_ = (xt - a) / 2, (xm - xe) / (2 * math.sqrt(3))   # tau on the axis
    theta = math.atan2(-t_, s_)
    # error of theta from the tau mass
    def theta_of(mt):
        x3 = math.sqrt(mt)
        aa = (xe + xm + x3) / 3
        return math.atan2((xm - xe) / (2 * math.sqrt(3)) * -1, (x3 - aa) / 2)
    sig = abs(theta_of(M_TAU + M_TAU_ERR) - theta_of(M_TAU - M_TAU_ERR)) / 2
    theta = abs(theta)
    print(f"   theta = {theta:.6f} +- {sig:.6f} rad   (2/9 = {2 / 9:.6f})")
    base = address(brannen(2 / 9), 24)
    print("   theta = 2/9      :", " ".join(base))
    stable = len(base)
    for shift in (-2, -1, 1, 2):
        s = address(brannen(2 / 9 + shift * sig), 24)
        n = 0
        while n < len(s) and s[n] == base[n]:
            n += 1
        stable = min(stable, n)
    print(f"   symbols that do not change within +-2 sigma: {stable}")
    print("   massless electron (theta = pi/12):", " ".join(address(brannen(math.pi / 12), 12)))
    print("   m_e = m_mu (theta = 0)           :", " ".join(address(brannen(1e-13), 12)))
    gold = (3 * phi - 1, 11.0, 26 + 21 * phi)
    print("   golden Koide triple (control)    :", " ".join(address(gold, 14)))

    print("\n4. Control: how often does a random point of the physical arc look 'special'?")
    rnd = random.Random(1)
    n_trials, hits = 20000, 0
    for _ in range(n_trials):
        th = rnd.uniform(0, math.pi / 12)
        if is_periodic(address(brannen(th), stable)):
            hits += 1
    lep = is_periodic(base[:stable])
    print(f"   periodic within the first {stable} symbols (pre-period <= 2, period <= 3; this can only")
    print("   detect the simplest special points - the golden triple above has period 6):")
    print(f"   lepton point: {'yes' if lep else 'no'};   random points: {hits}/{n_trials}"
          f" = {100 * hits / n_trials:.1f} %")

    print("\n5. Chain through the lepton triple (every three neighbours satisfy Koide exactly;")
    print("   computed from m_e, m_mu and the Koide value of m_tau).  NOT a prediction: see the doc.")
    xt_k = 2 * (xe + xm) + math.sqrt(3 * (xe * xe + xm * xm) + 12 * xe * xm)   # Koide root
    chain = [xe, xm, xt_k]
    for _ in range(2):
        chain.append(4 * (chain[-1] + chain[-2]) - chain[-3])
    for _ in range(4):
        chain.insert(0, 4 * (chain[0] + chain[1]) - chain[2])
    print("   sqrt(m):", ", ".join(f"{c:.4f}" for c in chain))
    print("   m (MeV):", ", ".join(("-" if c < 0 else "") + f"{c * c:.4g}" for c in chain),
          "  ('-' marks a negative root)")
    print(f"   growth factor of a chain: (5+sqrt21)/2 = {(5 + math.sqrt(21)) / 2:.5f}"
          f" in sqrt(m), {((5 + math.sqrt(21)) / 2) ** 2:.3f} in m")

    print("\n6. The same construction for n numbers: K_n = 2(sum x)^2 - n sum x^2")
    for n, c in family_check():
        what = {3: "Koide (hexagram)", 4: "Descartes: four tangent circles (star tetrahedron)",
                6: "six numbers"}[n]
        print(f"   n = {n}: jump x_k -> {c} * (sum of the others) - x_k; flips and jumps preserve "
              f"the form and commute for different k: ok   [{what}]")

    print("\n7. Control against numerology: is some set of known masses on the cone?")
    print("   (12 masses: e, mu, tau, six quarks, W, Z, H; positive roots only; the null model is")
    print("   the same search on 12 random masses, log-uniform over the same range)")
    for size, target, name in ((3, 2 / 3, "triple,     Q = 2/3 (Koide)"),
                               (4, 1 / 2, "quadruple,  Q = 1/2 (Descartes / star tetrahedron)")):
        q, combo, err, p = tuple_test(size, target)
        print(f"   {name}: best {'-'.join(combo)}: Q = {q:.6f} +- {err:.6f}, "
              f"|Q - target| = {abs(q - target):.2e};")
        print(f"      random masses give an equally close or closer set in {100 * p:.1f} % of cases")
    stage_report()


# ---------------------------------------------------------------- figure
def plane(v):
    """Klein-model coordinates in the plane x+y+z = 3 (tau at the top)."""
    s = sum(v) / 3
    x, y, z = (c / s for c in v)
    return (y - x) / math.sqrt(2), (2 * z - x - y) / math.sqrt(6)


def svg(path):
    """Two panels: the hexagram (Klein model, straight lines) and the tiling (Poincare model)."""
    rad = math.sqrt(3)                      # radius of the Koide circle in plane coordinates
    w, h = 1500, 884
    out = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" '
           f'font-family="sans-serif" font-size="15">',
           f'<rect width="{w}" height="{h}" fill="#ffffff"/>']
    hexagon = [(0, 1, 2), (1, 0, 2), (2, 0, 1), (2, 1, 0), (1, 2, 0), (0, 2, 1)]
    lep = plane(brannen(2 / 9))

    def arcs(cx, cy, r):
        res = []
        for k in range(3):
            ang0 = math.pi / 2 + 2 * math.pi * k / 3
            a1, a2 = ang0 - math.pi / 12, ang0 + math.pi / 12
            x1, y1 = cx + r * math.cos(a1), cy - r * math.sin(a1)
            x2, y2 = cx + r * math.cos(a2), cy - r * math.sin(a2)
            res.append(f'<path d="M {x1:.1f} {y1:.1f} A {r:.1f} {r:.1f} 0 0 0 {x2:.1f} {y2:.1f}" '
                       f'fill="none" stroke="#16a34a" stroke-width="7"/>')
        return res

    # ---------------- left panel: Klein model, the hexagram
    cx, cy, sc = 375, 415, 132
    def kl(v):
        x, y = plane(v)
        return cx + sc * x, cy - sc * y
    out.append(f'<text x="{cx}" y="34" text-anchor="middle" font-size="19" fill="#111827">'
               'Звезда из двух треугольников и окружность Коиде</text>')
    d = " ".join("%.1f,%.1f" % kl(v) for v in hexagon)
    out.append(f'<polygon points="{d}" fill="#fde9c8" stroke="#b7791f" stroke-width="2"/>')
    for tri, col in (([(3, 0, 0), (0, 3, 0), (0, 0, 3)], "#1f6feb"),
                     ([(-1, 2, 2), (2, -1, 2), (2, 2, -1)], "#c2410c")):
        d = " ".join("%.1f,%.1f" % kl(v) for v in tri)
        out.append(f'<polygon points="{d}" fill="none" stroke="{col}" stroke-width="2"/>')
    out.append(f'<circle cx="{cx}" cy="{cy}" r="{sc * rad:.1f}" fill="none" stroke="#111827" '
               'stroke-width="2.4"/>')
    out += arcs(cx, cy, sc * rad)
    lx, ly = cx + sc * lep[0], cy - sc * lep[1]
    out.append(f'<circle cx="{lx:.1f}" cy="{ly:.1f}" r="6" fill="#dc2626"/>')
    out.append(f'<text x="{lx + 12:.1f}" y="{ly - 10:.1f}" fill="#dc2626">e, &#956;, &#964;</text>')
    for v, name, dx, dy in (((0, 0, 3), "&#964;", 10, 6), ((3, 0, 0), "e", -22, 8),
                            ((0, 3, 0), "&#956;", 10, 8)):
        x, y = kl(v)
        out.append(f'<text x="{x + dx:.1f}" y="{y + dy:.1f}" fill="#1f6feb" font-size="20">{name}</text>')
    # neutrino states as mixtures of e, mu, tau: tribimaximal points and measured columns
    for i, c in enumerate(TBM_COLUMNS):
        x, y = kl(c)
        out.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="6.5" fill="#7c3aed" stroke="#ffffff" '
                   'stroke-width="1.5"/>')
        dx, dy = ((-34, 20), (12, 22), (-34, 26))[i]
        out.append(f'<text x="{x + dx:.1f}" y="{y + dy:.1f}" fill="#7c3aed" font-size="15">'
                   f'&#957;{"&#8321;&#8322;&#8323;".split(";")[i]};</text>')
    for mark, (s12, s13, _, s23, dlt) in zip(("x", "+"), NUFIT.values()):
        for c in pmns_columns(s12, s13, s23, dlt):
            x, y = kl(c)
            if mark == "x":
                out.append(f'<path d="M {x - 5:.1f} {y - 5:.1f} L {x + 5:.1f} {y + 5:.1f} M {x - 5:.1f} '
                           f'{y + 5:.1f} L {x + 5:.1f} {y - 5:.1f}" stroke="#7c3aed" stroke-width="2"/>')
            else:
                out.append(f'<path d="M {x - 6:.1f} {y:.1f} L {x + 6:.1f} {y:.1f} M {x:.1f} {y - 6:.1f} '
                           f'L {x:.1f} {y + 6:.1f}" stroke="#7c3aed" stroke-width="2"/>')
    for v, name, dx in (((0, 1, 2), "(0,1,2)", -30), ((1, 0, 2), "(1,0,2)", 30)):
        x, y = kl(v)
        out.append(f'<text x="{x + dx:.1f}" y="{y + 22:.1f}" text-anchor="middle" fill="#92400e" '
                   f'font-size="13">{name}</text>')
    for v, name, dx, dy, anchor in (((0, 1.5, 1.5), "m&#8337; = 0", 14, -4, "start"),
                                    ((1.5, 0, 1.5), "m&#956; = 0", -14, -4, "end"),
                                    ((1.5, 1.5, 0), "m&#964; = 0", 0, 20, "middle")):
        x, y = kl(v)
        out.append(f'<text x="{x + dx:.1f}" y="{y + dy:.1f}" text-anchor="{anchor}" fill="#1f6feb" '
                   f'font-size="14">{name}</text>')

    # ---------------- right panel: Poincare model, the tiling
    px, py, pr = 1125, 415, 330
    def po(v):
        x, y = plane(v)
        x, y = x / rad, y / rad
        f = 1 + math.sqrt(max(0.0, 1 - x * x - y * y))
        return px + pr * x / f, py - pr * y / f
    def edge(a, b, n=6):
        return [po(tuple(a[i] + (b[i] - a[i]) * t / n for i in range(3))) for t in range(n + 1)]
    out.append(f'<text x="{px}" y="34" text-anchor="middle" font-size="19" fill="#111827">'
               'Плоскость Лобачевского: мозаика из прямоугольных шестиугольников</text>')
    out.append(f'<circle cx="{px}" cy="{py}" r="{pr}" fill="#f8fafc" stroke="none"/>')
    group = words(RMAT + VMAT, 5)
    for g, depth in group.items():
        img = [tuple(sum(g[i][j] * v[j] for j in range(3)) for i in range(3)) for v in hexagon]
        corners = [po(v) for v in img]
        if max(abs(a[0] - b[0]) + abs(a[1] - b[1]) for a in corners for b in corners) < 3:
            continue                      # too small to see
        pts = []
        for a, b in zip(img, img[1:] + img[:1]):
            pts += edge(a, b)[:-1]
        d = " ".join(f"{x:.1f},{y:.1f}" for x, y in pts)
        fill = "#fde9c8" if depth == 0 else ("#e2e8f0" if depth % 2 else "#ffffff")
        stroke = "#b7791f" if depth == 0 else "#64748b"
        out.append(f'<polygon points="{d}" fill="{fill}" stroke="{stroke}" '
                   f'stroke-width="{2 if depth == 0 else 0.7}"/>')
    # the three lines "mass = 0" (blue) and the three lines of the Vieta jumps (orange)
    for k in range(3):
        for kind, col in (("wall", "#1f6feb"), ("jump", "#c2410c")):
            # two ideal end points of the line, then sample the chord between them
            ends = []
            for sgn in (1, -1):
                if kind == "wall":
                    ang = 2 * math.pi * k / 3 + math.pi / 2 + math.pi + sgn * math.pi / 4
                else:
                    ang = 2 * math.pi * k / 3 + math.pi / 2 + sgn * math.pi / 4
                ends.append((math.cos(ang), math.sin(ang)))
            pts = []
            for t in range(1, 60):
                x = ends[0][0] + (ends[1][0] - ends[0][0]) * t / 60
                y = ends[0][1] + (ends[1][1] - ends[0][1]) * t / 60
                f = 1 + math.sqrt(max(0.0, 1 - x * x - y * y))
                pts.append((px + pr * x / f, py - pr * y / f))
            d = " ".join(f"{x:.1f},{y:.1f}" for x, y in pts)
            out.append(f'<polyline points="{d}" fill="none" stroke="{col}" stroke-width="2.2"/>')
    out.append(f'<circle cx="{px}" cy="{py}" r="{pr}" fill="none" stroke="#111827" stroke-width="2.4"/>')
    out += arcs(px, py, pr)
    ang = math.atan2(lep[1], lep[0])
    lx, ly = px + pr * math.cos(ang), py - pr * math.sin(ang)
    out.append(f'<line x1="{px}" y1="{py}" x2="{lx:.1f}" y2="{ly:.1f}" stroke="#dc2626" '
               'stroke-width="1.4" stroke-dasharray="5 4"/>')
    out.append(f'<circle cx="{lx:.1f}" cy="{ly:.1f}" r="6" fill="#dc2626"/>')
    out.append(f'<text x="{lx + 12:.1f}" y="{ly - 10:.1f}" fill="#dc2626">e, &#956;, &#964;</text>')

    # ---------------- legend
    y0 = 782
    items = [("#111827", "чёрная окружность — окружность Коиде (Q = 2/3); для плоскости Лобачевского "
                         "это «бесконечность»"),
             ("#1f6feb", "синие линии — одна из масс равна нулю (стороны треугольника поколений)"),
             ("#c2410c", "оранжевые линии — один корень равен удвоенной сумме двух других "
                         "(стороны второго треугольника)"),
             ("#b7791f", "жёлтый шестиугольник — правильный, все углы прямые; вершины — "
                         "перестановки (0, 1, 2)"),
             ("#16a34a", "зелёные дуги — тройки Коиде с тремя положительными корнями;  "
                         "красная точка — электрон, мюон, тау"),
             ("#7c3aed", "фиолетовое — состояния нейтрино: кружки — три-бимаксимальные, "
                         "крестики — измеренные")]
    for n, (col, text) in enumerate(items):
        xx = 40 if n < 3 else 780
        yy = y0 + 24 * (n if n < 3 else n - 3)
        out.append(f'<rect x="{xx}" y="{yy - 11}" width="14" height="14" fill="{col}"/>')
        out.append(f'<text x="{xx + 22}" y="{yy + 1}" fill="#111827" font-size="14">{text}</text>')
    out.append('</svg>')
    with open(path, "w", encoding="utf-8") as f:
        f.write("\n".join(out) + "\n")
    print("figure written to", path)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    ap.add_argument("--svg", help="write the figure to this file instead of printing the report")
    args = ap.parse_args()
    if args.svg:
        svg(args.svg)
    else:
        report()


if __name__ == "__main__":
    main()
