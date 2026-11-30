#!/usr/bin/env python3
"""Are the six quark/lepton mixing angles related to the angles of the Koide geometry?

Dictionary fixed before looking (2026-11-23): structure angles
  2/9 rad, 1/9 rad, pi/12, pi/24, pi/8, pi/4, pi/6, pi/3, arctan(1/sqrt2), arctan(sqrt2)
and candidates  s, s/2, 2s, s1 + s2, |s1 - s2|  lying in (0, 90 deg).
Data: CKM from PDG 2024 (lambda, A, |Vub|), PMNS from NuFIT 6.0 (NO, IC19 w/o SK-atm) -- checked.
Null: six random angles, log-uniform in [0.1, 90] deg, same relative errors, same search.
Standard library only.
"""
import bisect, itertools, math, random

STRUCT = {"2/9 rad": 2 / 9, "1/9 rad": 1 / 9, "pi/12": math.pi / 12, "pi/24": math.pi / 24,
          "pi/8": math.pi / 8, "pi/4": math.pi / 4, "pi/6": math.pi / 6, "pi/3": math.pi / 3,
          "atan(1/sqrt2)": math.atan(1 / math.sqrt(2)), "atan(sqrt2)": math.atan(math.sqrt(2))}


def deg_from_sin(s, ds):
    return math.degrees(math.asin(s)), math.degrees(ds / math.sqrt(1 - s * s))


DATA = {"CKM theta12": deg_from_sin(0.22501, 0.00068), "CKM theta23": deg_from_sin(0.04183, 0.00079),
        "CKM theta13": deg_from_sin(0.003732, 0.000090),
        "PMNS theta12": (33.68, 0.72), "PMNS theta23": (48.5, 0.8), "PMNS theta13": (8.52, 0.11)}


def candidates():
    c = {}
    for n, v in STRUCT.items():
        for lab, x in ((n, v), (f"({n})/2", v / 2), (f"2*({n})", 2 * v)):
            c.setdefault(round(math.degrees(x), 9), lab)
    for (n1, v1), (n2, v2) in itertools.combinations(STRUCT.items(), 2):
        c.setdefault(round(math.degrees(v1 + v2), 9), f"{n1} + {n2}")
        c.setdefault(round(math.degrees(abs(v1 - v2)), 9), f"|{n1} - {n2}|")
    return sorted((k, v) for k, v in c.items() if 0 < k < 90)


def search(data, cand, keys):
    hits = []
    for name, (val, sig) in data.items():
        i = bisect.bisect(keys, val)
        for j in (i - 1, i):
            if 0 <= j < len(keys):
                d = abs(val - keys[j])
                hits.append((math.log2(90 / max(d, sig)), d / sig, f"{name} = {cand[j][1]}  ({keys[j]:.3f} vs {val:.3f} deg)"))
    return sorted(hits, reverse=True)


def main(trials=20000, seed=11):
    cand = candidates(); keys = [k for k, _ in cand]
    real = search(DATA, cand, keys)
    rng = random.Random(seed)
    best = []
    n_good = []
    real_good = sum(1 for h in real[::1] if h[1] <= 1.5)
    for _ in range(trials):
        d = {}
        for name, (val, sig) in DATA.items():
            v = math.exp(rng.uniform(math.log(0.1), math.log(90)))
            d[name] = (v, v * sig / val)
        r = search(d, cand, keys)
        best.append(r[0][0]); n_good.append(sum(1 for h in r if h[1] <= 1.5))
    best.sort()
    print(f"{len(cand)} candidate angles; {trials} random sets")
    print(f"best real hit {real[0][0]:.1f} bits; random sets at least as good: "
          f"{sum(1 for b in best if b >= real[0][0]) / trials:.3f}")
    print(f"real angles matched within 1.5 sigma by some candidate: {real_good} entries; random sets with "
          f"at least as many: {sum(1 for n in n_good if n >= real_good) / trials:.3f}")
    for g, pull, desc in real[:8]:
        print(f"   {g:5.1f} bits  {pull:5.1f} sigma   {desc}")


if __name__ == "__main__":
    main()
