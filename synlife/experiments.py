"""Experiments with controls for the stable model.  Run:  python -m synlife.experiments

Every test is reported next to its control: the same measurement on unrelated systems.
"""
import numpy as np

from .model import distance, invariants, make_system, mutate, simulate

STEPS, SKIP = 6000, 1000


def steady(sys, **kw):
    return simulate(sys, STEPS, **kw)[SKIP:]


def exp_boundedness(n=20):
    worst = 0.0
    for seed in range(n):
        s = make_system(seed)
        x0 = s.bound() * np.exp(2j * np.pi * np.random.default_rng(seed).random(s.K))
        worst = max(worst, np.max(np.abs(simulate(s, STEPS, x0=x0))) / s.bound())
    return worst


def exp_identity(n=20):
    """Distance of a system to itself under stress vs to unrelated systems."""
    rows = {"other initial state": [], "noise 5% of drive": [], "rescale x10": [], "unrelated system": []}
    for seed in range(n):
        s = make_system(seed)
        base = invariants(steady(s))
        rng = np.random.default_rng(1000 + seed)
        x0 = s.bound() * (rng.standard_normal(s.K) + 1j * rng.standard_normal(s.K)) / 2
        rows["other initial state"].append(distance(base, invariants(steady(s, x0=x0))))
        rows["noise 5% of drive"].append(distance(base, invariants(steady(s, noise=0.05, seed=seed))))
        rows["rescale x10"].append(distance(base, invariants(10 * steady(s))))
        rows["unrelated system"].append(distance(base, invariants(steady(make_system(5000 + seed)))))
    return rows


def exp_replication(n=20):
    """Child = copy of the parent's parameters started elsewhere, with mutation rate eps."""
    rows = {}
    for eps in (0.0, 0.01, 0.05, 0.2):
        ds = []
        for seed in range(n):
            p = make_system(seed)
            child = p if eps == 0 else mutate(p, eps, seed)
            rng = np.random.default_rng(2000 + seed)
            x0 = rng.standard_normal(p.K) + 1j * rng.standard_normal(p.K)
            ds.append(distance(invariants(steady(p)), invariants(steady(child, x0=x0))))
        rows[f"child, mutation {eps:g}"] = ds
    rows["unrelated system"] = [distance(invariants(steady(make_system(s))),
                                         invariants(steady(make_system(7000 + s)))) for s in range(n)]
    return rows


def exp_contraction(seed=0, T=60):
    """Measured sup-distance between two copies vs the proved bound q^t * initial distance."""
    s = make_system(seed)
    rng = np.random.default_rng(seed)
    x0, y0 = (rng.standard_normal(s.K) + 1j * rng.standard_normal(s.K) for _ in range(2))
    a, b = simulate(s, T, x0=x0), simulate(s, T, x0=y0)
    d = np.max(np.abs(a - b), axis=1)
    return float(np.max(d / (s.q ** np.arange(T + 1) * d[0])))


def separation(rows, control="unrelated system"):
    """Share of (self, control) pairs ranked correctly, per condition (1.0 = perfect separation)."""
    c = np.array(rows[control])
    return {k: float(np.mean(np.array(v)[:, None] < c[None, :])) for k, v in rows.items() if k != control}


def table(rows):
    for k, v in rows.items():
        print(f"   {k:22s} median {np.median(v):7.4f}   max {np.max(v):7.4f}   min {np.min(v):7.4f}")


def main():
    print(f"1. boundedness: largest |x| / proved bound over 20 systems = {exp_boundedness():.3f}  (must be <= 1; no clipping)")
    print(f"2. contraction: largest measured distance / proved bound q^t = {exp_contraction():.3f}  (must be <= 1)")
    print("3. identity (distance between invariants; lower = more similar)")
    r = exp_identity(); table(r)
    print("   separation from unrelated systems:", {k: round(v, 3) for k, v in separation(r).items()})
    print("4. replication")
    r = exp_replication(); table(r)
    print("   separation from unrelated systems:", {k: round(v, 3) for k, v in separation(r).items()})


if __name__ == "__main__":
    main()
