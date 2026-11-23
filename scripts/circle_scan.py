"""Does anything in the Koide circle figure single out the measured point on the fourth circle?

Figure (FHQM/KoideCircles.lean): unit circle C4, three circles of radius R = 6+3*sqrt(5) with
centres at distance D = sqrt(10)*R/3, 120 degrees apart.  The viewpoint P sits on C4 at Koide
angle theta (measured: 0.222225 +/- 0.000006 rad, from scripts/theta_candidates.py).

We scan a fixed, pre-declared family of "arc = straight length" conditions
    c * arc(P, mark) = dist(P, X)   and   c * arc(P, mark) = |power of P w.r.t. circle k| / R
and algebraic conditions (cross-ratios of P with the six intersection points equal to a simple
number), find every root theta in (0, pi/12), and count roots within 3 sigma of the measurement.
The expected number of chance hits is (number of roots) * (6 sigma / (pi/12)).
"""
import itertools, math

TH, SIG = 0.222225, 0.0000063  # theta = Theta/3
R = 6 + 3 * math.sqrt(5); D = math.sqrt(10) * R / 3
ALPHA = [0.0, -2 * math.pi / 3, -4 * math.pi / 3]
CENT = [(D * math.cos(a), D * math.sin(a)) for a in ALPHA]

def P(th):
    ph = th + math.pi
    return (math.cos(ph), math.sin(ph)), ph

def outer_intersections():
    pts = []
    for i, j in itertools.combinations(range(3), 2):
        (x1, y1), (x2, y2) = CENT[i], CENT[j]
        d = math.hypot(x2 - x1, y2 - y1); h = math.sqrt(R * R - d * d / 4)
        mx, my = (x1 + x2) / 2, (y1 + y2) / 2; ux, uy = (y2 - y1) / d, -(x2 - x1) / d
        pts += [(mx + h * ux, my + h * uy), (mx - h * ux, my - h * uy)]
    return pts

MARKS = [k * math.pi / 12 for k in range(24)]            # symmetric points and intersections
I6 = [a + s * math.pi / 4 for a in ALPHA for s in (1, -1)]  # intersections of C4 with outer
XS = [(0.0, 0.0)] + CENT + outer_intersections() + [(math.cos(m), math.sin(m)) for m in MARKS]
CS = [1, 2, 3, 1 / 2, 1 / 3, 2 / 3, 3 / 2]
SIMPLE = [-1, 2, 1 / 2, 3, 1 / 3, -2, -1 / 2, (1 + math.sqrt(5)) / 2, math.sqrt(2), 1 + math.sqrt(2),
          math.sqrt(3), 4, 1 / 4, 3 / 2, 2 / 3]

def arc(ph, m):
    d = (ph - m) % (2 * math.pi)
    return min(d, 2 * math.pi - d)

def conditions():
    for c in CS:
        for m in MARKS:
            for X in XS:
                yield (f"{c:.3g}*arc(P,{math.degrees(m):.0f}deg)=dist(P,{X[0]:.3f},{X[1]:.3f})",
                       lambda th, c=c, m=m, X=X: c * arc(P(th)[1], m) - math.dist(P(th)[0], X))
            for k in range(3):
                yield (f"{c:.3g}*arc(P,{math.degrees(m):.0f}deg)=|power_{k}|/R",
                       lambda th, c=c, m=m, k=k: c * arc(P(th)[1], m)
                       - abs(math.dist(P(th)[0], CENT[k]) ** 2 - R * R) / R)
    for trip in itertools.combinations(I6, 3):
        for a, b, c3 in itertools.permutations(trip):
            if a > b:
                continue
            for v in SIMPLE:
                def f(th, a=a, b=b, c3=c3, v=v):
                    p = P(th)[1]; s = lambda u, w: math.sin((u - w) / 2)
                    return s(p, a) * s(b, c3) - v * s(p, c3) * s(b, a)
                yield (f"crossratio(P;{math.degrees(a):.0f},{math.degrees(b):.0f},{math.degrees(c3):.0f})={v:.4g}", f)

def roots(f, lo=1e-9, hi=math.pi / 12 - 1e-9, n=400):
    out = []; xs = [lo + (hi - lo) * i / n for i in range(n + 1)]; fs = [f(x) for x in xs]
    for i in range(n):
        if fs[i] * fs[i + 1] < 0:
            a, b = xs[i], xs[i + 1]
            for _ in range(60):
                m = (a + b) / 2
                if f(a) * f(m) <= 0: b = m
                else: a = m
            out.append((a + b) / 2)
    return out

def main():
    nroots, hits, near = 0, [], []
    for name, f in conditions():
        for r in roots(f):
            nroots += 1
            z = (r - TH) / SIG
            if abs(z) < 3: hits.append((abs(z), name, r))
            elif abs(z) < 30: near.append((abs(z), name, r))
    exp = nroots * 6 * SIG / (math.pi / 12)
    print(f"roots in (0, pi/12): {nroots};  expected chance hits within 3 sigma: {exp:.2f}")
    print(f"hits within 3 sigma: {len(hits)}")
    for z, name, r in sorted(hits): print(f"  {z:5.2f} sigma  theta={r:.6f}  {name}")
    print(f"near misses (3..30 sigma): {len(near)}  (expected {nroots * 54 * SIG / (math.pi / 12):.2f})")
    for z, name, r in sorted(near)[:5]: print(f"  {z:5.1f} sigma  theta={r:.6f}  {name}")
    print(f"reference: theta = 2/9 is at {abs(2 / 9 - TH) / SIG:.2f} sigma")

if __name__ == "__main__":
    main()
