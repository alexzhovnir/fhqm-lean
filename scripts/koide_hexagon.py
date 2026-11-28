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
    print(f"   periodic within the first {stable} symbols (pre-period <= 2, period <= 3):")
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


# ---------------------------------------------------------------- figure
def plane(v):
    """Klein-model coordinates in the plane x+y+z = 3 (tau at the top)."""
    s = sum(v) / 3
    x, y, z = (c / s for c in v)
    return (y - x) / math.sqrt(2), (2 * z - x - y) / math.sqrt(6)


def svg(path):
    """Two panels: the hexagram (Klein model, straight lines) and the tiling (Poincare model)."""
    rad = math.sqrt(3)                      # radius of the Koide circle in plane coordinates
    w, h = 1500, 860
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
                         "красная точка — электрон, мюон, тау")]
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
