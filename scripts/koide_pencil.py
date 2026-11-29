#!/usr/bin/env python3
"""Lobachevsky, Descartes and the third member: Soddy's spheres and the lattice of the Flower of
Life.  Numerical companion of FHQM/KoidePencil.lean.

One pencil of forms  F_c = x^2 + y^2 + z^2 - c (xy + yz + zx):  F_c = 0  <=>  Q = c/(c + 2).
The Vieta jump x -> c (y + z) - x is integral for integer c, and the product of two jumps is
   c = 1: a rotation by 120 degrees      (mirrors cross at 60 degrees: hexagonal lattice, Soddy)
   c = 2: a limit rotation               (mirrors touch: Descartes, Heron)
   c = 4: a shift by (2 + sqrt3)^2       (mirrors diverge: Lobachevsky, Koide)
For c = 4/(n - 2) the form with n numbers is the cone at 45 degrees to the diagonal: n = 3, 4, 6.

Without arguments: report with checks and control tests.
With --svg FILE: the figure (three types of mirrors and the three circles in the triangle).
Standard library only.
"""
import argparse
import itertools
import math
import random
from fractions import Fraction

R3 = math.sqrt(3)
M_E, M_MU, M_TAU = 0.51099895, 105.6583755, 1776.93
# PDG 2024 masses in MeV (same values as scripts/koide_hexagon.py)
MASSES = {"e": 0.51099895, "mu": 105.6583755, "tau": 1776.93, "u": 2.16, "d": 4.70, "s": 93.5,
          "c": 1273.0, "b": 4183.0, "t": 172570.0, "W": 80369.2, "Z": 91188.0, "H": 125200.0}


# ---------------------------------------------------------------- forms and jumps
def form(c, v):
    return sum(a * a for a in v) - c * sum(a * b for a, b in itertools.combinations(v, 2))


def jump(c, k, v):
    return tuple(c * (sum(v) - v[k]) - v[k] if i == k else v[i] for i in range(len(v)))


def q_of(v):
    return sum(a * a for a in v) / sum(v) ** 2


def order_of_pair(c, n, limit=12):
    """Order of (jump_0 jump_1) on n numbers, None if larger than the limit."""
    rnd = random.Random(7)
    v0 = tuple(Fraction(rnd.randint(-9, 9)) for _ in range(n))
    v = v0
    for k in range(1, limit + 1):
        v = jump(c, 0, jump(c, 1, v))
        if v == v0:
            return k
    return None


def checks():
    rnd = random.Random(11)
    for n, c in ((3, 1), (3, 2), (3, 4), (4, 2), (5, 1), (6, 1)):
        for _ in range(100):
            v = tuple(Fraction(rnd.randint(-9, 9)) for _ in range(n))
            for k in range(n):
                assert form(c, jump(c, k, v)) == form(c, v)
                assert jump(c, k, jump(c, k, v)) == v
    # six numbers: every pair of jumps has order three
    for i, j in itertools.combinations(range(6), 2):
        v0 = tuple(Fraction(rnd.randint(-9, 9)) for _ in range(6))
        v = v0
        for _ in range(3):
            v = jump(1, i, jump(1, j, v))
        assert v == v0
    # Soddy section and doubled Koide triple
    for _ in range(100):
        a = [Fraction(rnd.randint(-9, 9)) for _ in range(5)]
        k6 = lambda v: 2 * sum(v) ** 2 - 6 * sum(t * t for t in v)
        assert k6(a + [0]) == 2 * (sum(a) ** 2 - 3 * sum(t * t for t in a))
        x, y, z = a[:3]
        k3 = 2 * (x + y + z) ** 2 - 3 * (x * x + y * y + z * z)
        assert k6([x, y, z, x, y, z]) == 4 * k3
    return True


# ---------------------------------------------------------------- control tests
def q_mass(ms):
    return sum(ms) / sum(math.sqrt(m) for m in ms) ** 2


def best_tuple(masses, size, target):
    best = None
    for combo in itertools.combinations(sorted(masses), size):
        q = q_mass([masses[c] for c in combo])
        if best is None or abs(q - target) < abs(best[0] - target):
            best = (q, combo)
    return best


def tuple_test(size, target, n_random=1000, seed=5):
    q, combo = best_tuple(MASSES, size, target)
    rnd = random.Random(seed)
    lo, hi = math.log(min(MASSES.values())), math.log(max(MASSES.values()))
    hits = 0
    for _ in range(n_random):
        fake = {str(i): math.exp(rnd.uniform(lo, hi)) for i in range(len(MASSES))}
        qr, _ = best_tuple(fake, size, target)
        if abs(qr - target) <= abs(q - target):
            hits += 1
    return q, combo, hits / n_random


# ---------------------------------------------------------------- report
def report():
    assert checks()
    print("1. One pencil of forms F_c = x^2+y^2+z^2 - c(xy+yz+zx);  F_c = 0  <=>  Q = c/(c+2)")
    names = {1: "hexagonal lattice (Flower of Life), Soddy's spheres",
             2: "Descartes' circles, Heron's formula",
             3: "(golden ratio: the factor is phi^4)",
             4: "Koide relation, Lobachevsky plane"}
    for c in (1, 2, 3, 4):
        tr = c * c - 2
        if abs(tr) < 2:
            kind = f"rotation of order {order_of_pair(c, 3)}"
        elif abs(tr) == 2:
            kind = "limit rotation (parabolic)"
        else:
            lam = (tr + math.sqrt(tr * tr - 4)) / 2
            kind = f"shift, factor {lam:.4f}"
        print(f"   c = {c}: Q = {Fraction(c, c + 2)},  trace of two jumps c^2-2 = {tr:3d}:"
              f" {kind:28s} {names[c]}")
    print(f"      c = 4: 7 + 4 sqrt3 = (2 + sqrt3)^2 = {(2 + R3) ** 2:.4f};"
          f"  c = 3: phi^4 = {((1 + 5 ** 0.5) / 2) ** 4:.4f}")
    print("   jumps preserve the forms and are involutions: checked on random integer tuples")

    print("\n2. The family at 45 degrees to the diagonal: n numbers, c = 4/(n - 2)")
    for n in (3, 4, 6):
        c = Fraction(4, n - 2)
        print(f"   n = {n}: c = {c}, Q = {Fraction(2, n)}, two jumps:"
              f" order {order_of_pair(c, n) or 'infinite'}")
    print("   six numbers: all 15 pairs of jumps have order three (checked)")
    v = (1, 1, 1, 0, 0, 0)
    orbit = [v]
    for k in (3, 4, 5, 0):
        v = jump(1, k, v)
        orbit.append(v)
    print("   integer sextuples on the cone:", " -> ".join(str(o) for o in orbit))
    print("   with one number zero the form is Soddy's (sum k)^2 = 3 sum k^2 for five tangent"
          " spheres;")
    print("   on a doubled triple (a,b,c,a,b,c) it is four times the Koide form (checked)")

    print("\n3. Soddy's spheres on a table")
    r = 2 - R3
    centres = [((1.0, 0.0, 1.0), 1.0), ((-1.0, 0.0, 1.0), 1.0), ((0.0, r, r), r), ((0.0, -r, r), r)]
    worst = 0.0
    for (c1, r1), (c2, r2) in itertools.combinations(centres, 2):
        worst = max(worst, abs(math.dist(c1, c2) - (r1 + r2)))
    for c1, r1 in centres:
        worst = max(worst, abs(c1[2] - r1))                     # tangent to the plane z = 0
    curv = [0.0, 1.0, 1.0, 1 / r, 1 / r]
    print(f"   a plane, two unit balls and two balls of radius 2 - sqrt3 = {r:.6f}: all ten"
          f" tangencies hold to {worst:.1e}")
    print(f"   curvatures (0, 1, 1, 2+sqrt3, 2+sqrt3): (sum)^2 - 3 sum^2 ="
          f" {sum(curv) ** 2 - 3 * sum(k * k for k in curv):.1e}")
    k3 = lambda x: 2 * sum(x) ** 2 - 3 * sum(t * t for t in x)
    print(f"   the triple (0, 1, 2+sqrt3) is the massless point of the Koide circle: form ="
          f" {k3((0.0, 1.0, 2 + R3)):.1e};  2 + sqrt3 = cot 15 deg = {1 / math.tan(math.pi / 12):.6f}")
    print("   three unit balls on a table and the ball in the gap: radius 1/3 (curvatures 1,1,1,0,3)")

    print("\n4. The three circles in the triangle (numbers with sum 1: Q = sum of squares)")
    x = [math.sqrt(m) for m in (M_E, M_MU, M_TAU)]
    p = [t / sum(x) for t in x]
    for name, q in (("centre", Fraction(1, 3)), ("inscribed circle", Fraction(1, 2)),
                    ("Koide circle", Fraction(2, 3)), ("circumscribed circle", Fraction(1))):
        print(f"   {name:21s} Q = {str(q):3s}  r^2 = Q - 1/3 = {str(q - Fraction(1, 3)):3s}")
    print("   areas 1 : 2 : 4;  r_Koide^2 = r_in * r_out")
    print(f"   leptons: weights {p[0]:.5f}, {p[1]:.5f}, {p[2]:.5f};  r^2 = {q_of(p) - 1 / 3:.6f}"
          f" (1/3 = {1 / 3:.6f})")

    print("\n5. Control: do known masses single out the other members?")
    print("   (12 masses: 9 charged fermions, W, Z, H; random = 12 log-uniform masses, same range)")
    for size, target, label in ((3, 0.5, "three numbers, Q = 1/2 (Heron/Descartes)"),
                                (5, 1 / 3, "five numbers, Q = 1/3 (Soddy)"),
                                (6, 1 / 3, "six numbers, Q = 1/3 (third member)")):
        q, combo, frac = tuple_test(size, target)
        print(f"   {label}: closest {'-'.join(combo)}, Q = {q:.5f}"
              f" (off by {abs(q - target):.5f}); random sets do as well in {100 * frac:.0f} %")
    print("   -> nothing beyond chance; the third member is a statement of geometry, not of data.")


# ---------------------------------------------------------------- figure
def svg(path):
    w, h = 1500, 660
    ink, blue, orange, green, red, grey = "#111827", "#1f6feb", "#c2410c", "#16a34a", "#dc2626", "#9ca3af"
    out = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" '
           f'font-family="sans-serif" font-size="15">',
           f'<rect width="{w}" height="{h}" fill="#ffffff"/>']
    centres = [190, 560, 930, 1300]
    cy = 300
    titles = [("c = 1,  Q = 1/3", "Цветок Жизни · шары Содди", "стенки пересекаются под 60°:",
               "два прыжка — поворот на 120°"),
              ("c = 2,  Q = 1/2", "Декарт", "стенки касаются:", "два прыжка — предельный поворот"),
              ("c = 4,  Q = 2/3", "Лобачевский · Коиде", "стенки расходятся:",
               "два прыжка — сдвиг в (2+√3)² раз"),
              ("три окружности", "в одном треугольнике", "площади 1 : 2 : 4;",
               "красная точка — электрон, мюон, тау")]
    for cx, (t1, t2, b1, b2) in zip(centres, titles):
        out.append(f'<text x="{cx}" y="40" text-anchor="middle" font-size="20" fill="{ink}">{t1}</text>')
        out.append(f'<text x="{cx}" y="66" text-anchor="middle" font-size="17" fill="{ink}">{t2}</text>')
        out.append(f'<text x="{cx}" y="520" text-anchor="middle" font-size="15" fill="{ink}">{b1}</text>')
        out.append(f'<text x="{cx}" y="542" text-anchor="middle" font-size="15" fill="{ink}">{b2}</text>')

    # ---------- panel 1: the Flower of Life and an equilateral triangle
    cx, rr = centres[0], 44.0
    out.append(f'<clipPath id="p1"><circle cx="{cx}" cy="{cy}" r="176"/></clipPath>')
    out.append('<g clip-path="url(#p1)">')
    tri = [(0.0, 0.0), (2 * rr, 0.0), (rr, R3 * rr)]
    gx, gy = sum(t[0] for t in tri) / 3, sum(t[1] for t in tri) / 3
    for a in range(-6, 7):
        for b in range(-6, 7):
            px, py = (a + b / 2) * rr - gx, (b * R3 / 2) * rr - gy
            if math.hypot(px, py) <= 3.05 * rr:
                out.append(f'<circle cx="{cx + px:.1f}" cy="{cy - py:.1f}" r="{rr:.1f}" fill="none" '
                           f'stroke="{grey}" stroke-width="1.2"/>')
    pts = [(cx + x - gx, cy - (y - gy)) for x, y in tri]
    for i in range(3):
        (x1, y1), (x2, y2) = pts[i], pts[(i + 1) % 3]
        dx, dy = x2 - x1, y2 - y1
        out.append(f'<line x1="{x1 - 3 * dx:.1f}" y1="{y1 - 3 * dy:.1f}" x2="{x2 + 3 * dx:.1f}" '
                   f'y2="{y2 + 3 * dy:.1f}" stroke="{orange}" stroke-width="2.6"/>')
    out.append('</g>')
    out.append(f'<circle cx="{cx}" cy="{cy}" r="176" fill="none" stroke="{grey}" stroke-width="1"/>')
    out.append('<polygon points="' + " ".join(f"{x:.1f},{y:.1f}" for x, y in pts)
               + f'" fill="{orange}" fill-opacity="0.18" stroke="none"/>')
    out.append(f'<text x="{pts[0][0] + 20:.1f}" y="{pts[0][1] - 8:.1f}" font-size="14" '
               f'fill="{orange}">60°</text>')

    # ---------- panel 2: Descartes' circles
    cx, u = centres[1], 76.0
    d = 2 * u / R3
    for k in range(3):
        ang = math.pi / 2 + 2 * math.pi * k / 3
        out.append(f'<circle cx="{cx + d * math.cos(ang):.1f}" cy="{cy - d * math.sin(ang):.1f}" '
                   f'r="{u:.1f}" fill="{blue}" fill-opacity="0.10" stroke="{blue}" stroke-width="2.4"/>')
    out.append(f'<circle cx="{cx}" cy="{cy}" r="{d - u:.1f}" fill="{orange}" fill-opacity="0.35" '
               f'stroke="{orange}" stroke-width="2.2"/>')
    out.append(f'<circle cx="{cx}" cy="{cy}" r="{d + u:.1f}" fill="none" stroke="{orange}" '
               f'stroke-width="2.2"/>')

    # ---------- panel 3: the right-angled hexagon in the Poincare disc
    cx, rd = centres[2], 172.0
    out.append(f'<circle cx="{cx}" cy="{cy}" r="{rd}" fill="#f9fafb" stroke="{ink}" stroke-width="2.2"/>')

    def wall(theta, n=40):
        cxx, cyy = math.sqrt(2) * math.cos(theta), math.sqrt(2) * math.sin(theta)
        res = []
        for i in range(n + 1):
            beta = theta + math.pi * 3 / 4 + (math.pi / 2) * i / n
            res.append((cx + rd * (cxx + math.cos(beta)), cy - rd * (cyy + math.sin(beta))))
        return res

    hexpts = []
    for k in range(6):
        theta = math.pi / 6 + k * math.pi / 3
        cxx, cyy = math.sqrt(2) * math.cos(theta), math.sqrt(2) * math.sin(theta)
        for i in range(21):                       # the part of the wall between two hexagon vertices
            beta = theta + math.pi + (math.pi / 12 - (math.pi / 6) * i / 20)
            hexpts.append((cx + rd * (cxx + math.cos(beta)), cy - rd * (cyy + math.sin(beta))))
    out.append('<polygon points="' + " ".join(f"{x:.1f},{y:.1f}" for x, y in hexpts)
               + '" fill="#fde68a" fill-opacity="0.75" stroke="none"/>')
    for k in range(6):
        theta = math.pi / 6 + k * math.pi / 3
        col = orange if k % 2 == 0 else blue
        out.append('<polyline points="' + " ".join(f"{x:.1f},{y:.1f}" for x, y in wall(theta))
                   + f'" fill="none" stroke="{col}" stroke-width="2.6"/>')

    # ---------- panel 4: the three circles in the triangle
    cx, rc = centres[3], 172.0
    vert = [(cx + rc * math.cos(a), cy - rc * math.sin(a))
            for a in (math.pi / 2, math.pi * 7 / 6, math.pi * 11 / 6)]            # tau, e, mu
    out.append(f'<circle cx="{cx}" cy="{cy}" r="{rc:.1f}" fill="none" stroke="{grey}" stroke-width="1.6"/>')
    out.append('<polygon points="' + " ".join(f"{x:.1f},{y:.1f}" for x, y in vert)
               + f'" fill="#f9fafb" stroke="{ink}" stroke-width="2"/>')
    out.append(f'<circle cx="{cx}" cy="{cy}" r="{rc / 2:.1f}" fill="{blue}" fill-opacity="0.10" '
               f'stroke="{blue}" stroke-width="2.4"/>')
    rk = rc / math.sqrt(2)
    out.append(f'<circle cx="{cx}" cy="{cy}" r="{rk:.1f}" fill="none" stroke="{green}" '
               f'stroke-width="1.6" stroke-dasharray="5 5"/>')
    for a0 in (math.pi / 2, math.pi * 7 / 6, math.pi * 11 / 6):       # all three roots positive
        a1, a2 = a0 - math.pi / 12, a0 + math.pi / 12
        out.append(f'<path d="M {cx + rk * math.cos(a1):.1f} {cy - rk * math.sin(a1):.1f} '
                   f'A {rk:.1f} {rk:.1f} 0 0 0 {cx + rk * math.cos(a2):.1f} {cy - rk * math.sin(a2):.1f}" '
                   f'fill="none" stroke="{green}" stroke-width="6"/>')
    out.append(f'<circle cx="{cx}" cy="{cy}" r="4" fill="{orange}"/>')
    x = [math.sqrt(m) for m in (M_E, M_MU, M_TAU)]
    p = [t / sum(x) for t in x]                                                  # e, mu, tau
    lx = p[0] * vert[1][0] + p[1] * vert[2][0] + p[2] * vert[0][0]
    ly = p[0] * vert[1][1] + p[1] * vert[2][1] + p[2] * vert[0][1]
    out.append(f'<circle cx="{lx:.1f}" cy="{ly:.1f}" r="6.5" fill="{red}"/>')
    for (vx, vy), name, dx, dy in zip(vert, ("τ", "e", "μ"), (0, -16, 16), (-10, 18, 18)):
        out.append(f'<text x="{vx + dx:.1f}" y="{vy + dy:.1f}" text-anchor="middle" font-size="18" '
                   f'fill="{ink}">{name}</text>')
    labels = [(cx + 10, cy + 5, "Q = 1/3", orange, "start"),
              (cx, cy - rc / 2 + 24, "Q = 1/2", blue, "middle"),
              (cx, cy + rc / math.sqrt(2) + 20, "Q = 2/3", green, "middle"),
              (cx + rc * 0.80, cy - rc * 0.70, "Q = 1", grey, "start")]
    for tx, ty, text, col, anchor in labels:
        out.append(f'<text x="{tx:.1f}" y="{ty:.1f}" text-anchor="{anchor}" font-size="15" '
                   f'fill="{col}">{text}</text>')

    foot = ["Одна формула  x² + y² + z² = c·(xy + yz + zx):  при c = 1, 2, 4 получается Q = 1/3, 1/2, 2/3.  "
            "«Прыжок» x → c·(y + z) − x — отражение в стенке.",
            "Три случая отличаются тем, как встречаются две стенки.  Слева: любые три стенки дают решётку "
            "Цветка Жизни; в пространстве это пять касающихся шаров Содди.",
            "В центре: касающиеся окружности Декарта.  Справа: шестиугольник с прямыми углами на плоскости "
            "Лобачевского.  Толстые зелёные дуги: все три корня положительны (±15° от вершины)."]
    for n, line in enumerate(foot):
        out.append(f'<text x="{w / 2}" y="{584 + 23 * n}" text-anchor="middle" font-size="14" '
                   f'fill="{ink}">{line}</text>')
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
