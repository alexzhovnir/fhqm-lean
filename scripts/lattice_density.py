#!/usr/bin/env python3
"""Does m = m0 * phi^n * pi^(S/2) with freely chosen integers (n, S) fit particle masses better
than it fits random numbers?

Inputs:
  * masses: PDG 2024 summary tables (checked 2026-11-23); the Higgs mass is the reference (0, 0);
  * assignments (n, S): fhuft, CODE/FHQM-ORG/FHQM_v4/data/assignments/assign_auto.v4.json.

Three numbers are compared, all as |ln(m_pred / m)|:
  1. the model on the 11 real masses;
  2. random masses (log-uniform between m_e and m_t) with the BEST lattice point in the same
     window and with the same parity rule (exhaustive search);
  3. random masses with the search used by fhuft's own null test
     (FHQM_v4/fhqm/operator/assignment/infer_ns.py: coarse grid with step = range // 50, then the
     L1-neighbours of the 10 best coarse points) -- reproduced here to explain why that null test
     reported ~1.2 % for random masses.
Also: information balance in bits per particle.  Standard library only.
"""
import bisect, math, random, statistics

PHI = (1 + 5 ** 0.5) / 2
LPHI, LPI2 = math.log(PHI), math.log(math.pi) / 2
MASS = {"e": 0.51099895, "mu": 105.6583755, "tau": 1776.93, "u": 2.16, "d": 4.70, "s": 93.5,
        "c": 1273.0, "b": 4183.0, "t": 172570.0, "W": 80369.2, "Z": 91188.0, "H": 125200.0}
ASSIGN = {"e": (111, -115), "mu": (40, -46), "tau": (9, -15), "u": (45, -57), "d": (-64, 36),
          "s": (-34, 16), "c": (-25, 13), "b": (75, -69), "t": (-104, 88), "W": (30, -26),
          "Z": (-97, 81), "H": (0, 0)}


def lattice(n_max):
    return sorted(n * LPHI + s * LPI2 for n in range(-n_max, n_max + 1)
                  for s in range(-n_max, n_max + 1) if (n - s) % 2 == 0)


def nearest(vals, x):
    i = bisect.bisect(vals, x)
    return min(abs(x - vals[j]) for j in (i - 1, i) if 0 <= j < len(vals))


def coarse_search(x, n_max):
    """fhuft's infer_ns: coarse grid, then L1-neighbours of the 10 best coarse points."""
    step = max(1, (2 * n_max) // 50)
    grid = [(abs(n * LPHI + s * LPI2 - x), n, s) for n in range(-n_max, n_max + 1, step)
            for s in range(-n_max, n_max + 1, step)]
    grid.sort()
    best = grid[0][0]
    for _, n, s in grid[:10]:
        for dn, ds in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            if abs(n + dn) <= n_max and abs(s + ds) <= n_max:
                best = min(best, abs((n + dn) * LPHI + (s + ds) * LPI2 - x))
    return best


def main(trials=20000, seed=5):
    m_h = MASS["H"]
    resid = {p: abs(math.log(MASS[p] / m_h) - (n * LPHI + s * LPI2)) for p, (n, s) in ASSIGN.items() if p != "H"}
    n_max = max(max(abs(n), abs(s)) for n, s in ASSIGN.values())
    vals = lattice(n_max)
    lo, hi = math.log(MASS["e"] / m_h), math.log(MASS["t"] / m_h)
    rng = random.Random(seed)
    xs = [rng.uniform(lo, hi) for _ in range(trials)]
    exact = sorted(nearest(vals, x) for x in xs)
    coarse = sorted(coarse_search(x, 150) for x in xs[:2000])
    pct = lambda v: 100 * (math.exp(v) - 1)
    print(f"window: |n|, |S| <= {n_max}; lattice points with the parity rule: {len(vals)}")
    print("1. model on real masses:   mean |error| = %.3f %%, median = %.3f %%, max = %.3f %%" % (
        pct(statistics.fmean(resid.values())), pct(statistics.median(resid.values())), pct(max(resid.values()))))
    print("2. random masses, exhaustive search: mean = %.3f %%, median = %.3f %%, 95%% = %.3f %%" % (
        pct(statistics.fmean(exact)), pct(exact[len(exact) // 2]), pct(exact[int(0.95 * len(exact))])))
    print("3. random masses, fhuft null-test search (coarse grid): mean = %.2f %%, median = %.2f %%" % (
        pct(statistics.fmean(coarse)), pct(coarse[len(coarse) // 2])))
    worse = sum(1 for _ in range(2000)
                if statistics.fmean(rng.sample(exact, len(resid))) <= statistics.fmean(resid.values())) / 2000
    print(f"   share of random 11-mass sets fitted at least as well as the real one: {worse:.2f}")
    bits_spent = 2 * math.log2(2 * n_max + 1) - 1
    bits_gained = math.log2((hi - lo) / (2 * statistics.fmean(resid.values())))
    print(f"information per particle: {bits_spent:.1f} bits to state (n, S) vs {bits_gained:.1f} bits of mass "
          f"explained  ->  net {bits_gained - bits_spent:+.1f} bits")


if __name__ == "__main__":
    main()
