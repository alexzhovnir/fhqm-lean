#!/usr/bin/env python3
"""formula_check — does a "numbers = unit * a^n * b^s * ..." formula say anything about the data?

A formula with freely chosen integer exponents can fit any numbers if the allowed exponents are
many.  This tool measures that directly.  For your values and your formula it reports

  1. the fit: mean relative error of the best lattice point for each value (or of the exponents
     you claim, with --exponents);
  2. the control: the same fit for random numbers spread over the same range;
  3. the share of random data sets fitted at least as well as yours (a p-value);
  4. the information balance: bits needed to write the exponents vs bits of precision explained.

Standard library only.  Examples:

  # particle masses in MeV, formula unit * phi^n * pi^(s/2), |n|, |s| <= 115, unit = last value
  python tools/formula_check.py --bases phi,pi:2 --max-exp 115 --unit last \\
      --values 0.51099895,105.6583755,1776.93,2.16,4.70,93.5,1273,4183,172570,80369.2,91188,125200

  # a formula that really holds: powers of two with small exponents
  python tools/formula_check.py --bases 2 --max-exp 12 --unit 1 --values 2,8,64,1024,4096

Bases: a number or one of phi, pi, e, sqrt2; "name:d" allows exponents in steps of 1/d.
"""
import argparse
import bisect
import itertools
import math
import random
import statistics

NAMED = {"phi": (1 + 5 ** 0.5) / 2, "pi": math.pi, "e": math.e, "sqrt2": 2 ** 0.5}


def parse_bases(text):
    out = []
    for item in text.split(","):
        name, _, div = item.partition(":")
        base = NAMED[name] if name in NAMED else float(name)
        if base <= 0 or base == 1:
            raise SystemExit(f"base must be positive and different from 1: {item}")
        out.append((name, math.log(base) / (int(div) if div else 1)))
    return out


def lattice(steps, max_exp):
    """All values sum_i k_i * step_i with |k_i| <= max_exp, sorted (log domain)."""
    pts = [0.0]
    for step in steps:
        pts = [p + k * step for p in pts for k in range(-max_exp, max_exp + 1)]
    return sorted(pts)


def nearest(pts, x):
    i = bisect.bisect(pts, x)
    return min(abs(x - pts[j]) for j in (i - 1, i) if 0 <= j < len(pts))


def analyse(values, bases, max_exp, unit, claimed=None, trials=2000, seed=0):
    steps = [s for _, s in bases]
    n_points = (2 * max_exp + 1) ** len(steps)
    if n_points > 5_000_000:
        raise SystemExit(f"{n_points} lattice points is too many; lower --max-exp or the number of bases")
    logs = [math.log(v / unit) for v in values]
    data = [x for x in logs if abs(x) > 1e-12] or logs          # the unit itself is not a test
    if claimed is not None:
        resid = [abs(x - sum(k * s for k, s in zip(ks, steps))) for x, ks in zip(logs, claimed)]
        resid = [r for r, x in zip(resid, logs) if abs(x) > 1e-12] or resid
    else:
        pts = lattice(steps, max_exp)
        resid = [nearest(pts, x) for x in data]
    pts = lattice(steps, max_exp)
    lo, hi = min(data), max(data)
    span = max(hi - lo, 1e-9)
    rng = random.Random(seed)
    pool = [nearest(pts, rng.uniform(lo, hi)) for _ in range(20000)]
    observed = statistics.fmean(resid)
    as_good = sum(statistics.fmean(rng.choices(pool, k=len(resid))) <= observed for _ in range(trials)) / trials
    bits_spent = len(steps) * math.log2(2 * max_exp + 1)
    bits_gained = math.log2(span / (2 * observed)) if observed > 0 else float("inf")
    return {"n": len(resid), "points": n_points, "observed": observed, "random": statistics.fmean(pool),
            "p": as_good, "bits_spent": bits_spent, "bits_gained": bits_gained}


def verdict(r):
    if r["p"] <= 0.01 and r["bits_gained"] > r["bits_spent"]:
        return "the formula fits your data much better than random numbers and explains more than it costs."
    if r["p"] <= 0.01:
        return ("the fit beats random numbers, but writing the exponents costs more information than the "
                "fit explains; try a smaller exponent range.")
    if r["p"] <= 0.05:
        return "weak evidence only; with one formula tried this is borderline, with several tried it is nothing."
    return "random numbers are fitted about as well: the agreement carries no information."


def report(r):
    pct = lambda v: 100 * (math.exp(v) - 1)
    print(f"values tested: {r['n']};  lattice points available: {r['points']}")
    print(f"1. your data:      mean relative error {pct(r['observed']):.4g} %")
    print(f"2. random numbers: mean relative error {pct(r['random']):.4g} %")
    print(f"3. share of random data sets fitted at least as well as yours: {r['p']:.3f}")
    print(f"4. information per value: {r['bits_spent']:.1f} bits to write the exponents, "
          f"{r['bits_gained']:.1f} bits explained  (net {r['bits_gained'] - r['bits_spent']:+.1f})")
    print("verdict: " + verdict(r))


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--values", help="comma-separated positive numbers")
    ap.add_argument("--file", help="text file with one positive number per line")
    ap.add_argument("--bases", required=True, help="e.g. phi,pi:2")
    ap.add_argument("--max-exp", type=int, required=True, help="largest |exponent index| allowed")
    ap.add_argument("--unit", default="last", help="'first', 'last' or a number (the value with all exponents 0)")
    ap.add_argument("--exponents", help="claimed exponents per value, e.g. '111,-115;40,-46;...'")
    ap.add_argument("--trials", type=int, default=2000)
    ap.add_argument("--seed", type=int, default=0)
    a = ap.parse_args(argv)
    if a.file:
        values = [float(line) for line in open(a.file) if line.strip()]
    elif a.values:
        values = [float(v) for v in a.values.split(",")]
    else:
        raise SystemExit("give --values or --file")
    if any(v <= 0 for v in values):
        raise SystemExit("all values must be positive")
    unit = values[0] if a.unit == "first" else values[-1] if a.unit == "last" else float(a.unit)
    claimed = None
    if a.exponents:
        claimed = [tuple(int(k) for k in grp.split(",")) for grp in a.exponents.split(";")]
        if len(claimed) != len(values):
            raise SystemExit("--exponents needs one group per value")
    r = analyse(values, parse_bases(a.bases), a.max_exp, unit, claimed, a.trials, a.seed)
    report(r)
    return r


if __name__ == "__main__":
    main()
