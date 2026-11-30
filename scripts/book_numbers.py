"""Pass 75: every number of a text against the Brannen angle (rules fixed in docs/PREDICTIONS.md, section 58).

Usage: python3 -I scripts/book_numbers.py TEXT [TEXT ...]
The texts (the user's copies of the two volumes) are not part of the repository; only numbers are read from them.
"""
import bisect
import math
import random
import re
import sys

PI = math.pi
DELTA, SIG = 0.2222248, 6.3e-6
TOL = 3 * SIG


def numbers(text):
    """All numbers of a text and the pairs standing in one sentence."""
    singles, pairs, fracs = set(), set(), set()
    for sent in re.split(r"[.!?…]\s+|\n{2,}", text):
        found = []
        for m in re.finditer(r"(?<![\w/])(\d{1,4})\s*/\s*(\d{1,4})(?![\w/])", sent):
            a, b = int(m.group(1)), int(m.group(2))
            if 0 < b <= 1000 and a <= 1000:
                fracs.add((a, b))
        for m in re.finditer(r"(?<![\w,.])(\d{1,4}(?:[.,]\d{1,6})?)(?![\w])", sent):
            v = float(m.group(1).replace(",", "."))
            if 0 < v <= 1000:
                found.append(v)
        singles.update(found)
        u = sorted(set(found))
        if 2 <= len(u) <= 8:
            for i in range(len(u)):
                for j in range(i + 1, len(u)):
                    pairs.add((u[j], u[i]))
    return singles, pairs, fracs


def candidates(singles, pairs, fracs):
    """(value compared with an angle in radians, rule, description)."""
    out = []
    for v in singles:
        out.append((v, "C1 rad", f"{v:g}"))
        out.append((v * PI / 180, "C2 deg", f"{v:g} deg"))
        if v > 1:
            out.append((2 * PI / v, "C2 turn", f"1/{v:g} turn"))
    for a, b in fracs:
        v = a / b
        out.append((v, "C1 rad", f"{a}/{b}"))
        out.append((v * 2 * PI, "C2 turn", f"{a}/{b} turn"))
    for a, b in pairs:
        out.append((PI / 4 * (a - b) / (a + b), "C3 rates", f"{a:g}:{b:g}"))
        out.append((b / a, "C4 ratio", f"{b:g}/{a:g}"))
        out.append((a / b, "C4 ratio", f"{a:g}/{b:g}"))
    return out


def targets(d):
    g = PI / 12 - d
    return [("delta", d, TOL), ("gap", g, TOL), ("3 delta", 3 * d, 3 * TOL)]


def hits(vals, d, rules):
    n = 0
    lst = []
    for tn, t, tol in targets(d):
        i = bisect.bisect_left(vals, (t - tol,))
        while i < len(vals) and vals[i][0] <= t + tol:
            if not (rules[i] == "C3 rates" and tn == "3 delta"):
                n += 1
                lst.append((tn, vals[i]))
            i += 1
    return n, lst


def main(paths):
    singles, pairs, fracs = set(), set(), set()
    for p in paths:
        s, pr, f = numbers(open(p, encoding="utf-8", errors="ignore").read())
        singles |= s
        pairs |= pr
        fracs |= f
    cand = sorted(set(candidates(singles, pairs, fracs)))
    rules = [c[1] for c in cand]
    print(f"{len(singles)} distinct numbers, {len(fracs)} fractions a/b, {len(pairs)} pairs within a sentence -> {len(cand)} candidate values.")
    n0, lst = hits(cand, DELTA, rules)
    print(f"measured angle {DELTA}: {n0} hits within three errors")
    for tn, (v, rule, desc) in lst:
        print(f"    {tn:8s} <- {rule:9s} {desc:16s} = {v:.6f}")
    rng = random.Random(75)
    ctrl = sorted(hits(cand, rng.uniform(0.15, 0.26), rules)[0] for _ in range(2000))
    print(f"control, 2000 foreign angles: mean {sum(ctrl) / len(ctrl):.2f} hits, median {ctrl[len(ctrl) // 2]}, "
          f"{sum(c >= n0 for c in ctrl) / len(ctrl) * 100:.1f} per cent have at least {n0}; maximum {ctrl[-1]}.")
    distinct = sorted(set(round(v[0], 9) for _, v in lst))
    print(f"distinct values among the hits: {len(distinct)} ({', '.join(f'{x:.6f}' for x in distinct)}).")
    print("second control (added after the first run): the same count for other simple fractions taken as the angle:")
    for a, b in ((1, 6), (2, 11), (1, 5), (2, 9), (1, 4)):
        n, l2 = hits(cand, a / b, rules)
        print(f"    {a}/{b}: {n} hits, {len(set(round(v[0], 9) for _, v in l2))} distinct values")
    simple = sorted(set((a, b) for a, b in fracs if b <= 12))
    print("fractions a/b with denominator up to 12 that occur in the text: " + ", ".join(f"{a}/{b}" for a, b in simple))
    print(f"2/9 occurs as a fraction: {(2, 9) in fracs}; 2/3: {(2, 3) in fracs}; the pair (9, 2) in one sentence: {(9.0, 2.0) in pairs}.")


if __name__ == "__main__":
    main(sys.argv[1:])
