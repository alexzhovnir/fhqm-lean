#!/usr/bin/env python3
"""What fixes the second number of the charged-lepton structure, the invariant angle Theta = 3*theta?

Measured Theta (PDG 2024 masses, Koide amplitude fitted) with its error from the tau mass, compared
with values that natural mechanisms or "nice" constants would give. Standard library only.
"""
import math

ME, MMU, MTAU, D_MTAU = 0.51099895, 105.6583755, 1776.93, 0.09
PHI = (1 + 5 ** 0.5) / 2


def big_theta(mt):
    x = [math.sqrt(v) for v in (ME, MMU, mt)]
    m = sum(x) / 3
    d = [xi / m - 1 for xi in x]
    a = math.sqrt(2 / 3 * sum(di * di for di in d))
    return 3 * math.acos(max(d) / a)


def thermal_theta():
    """Three Boltzmann weights 1 : r : r^2 with purity 2/3 (r^2 - 5r + 1 = 0)."""
    r = (5 - math.sqrt(21)) / 2
    x = sorted([1.0, r, r * r])
    m = sum(x) / 3
    return 3 * math.acos((x[2] / m - 1) / math.sqrt(2))


def main():
    th = big_theta(MTAU)
    sig = abs(big_theta(MTAU + D_MTAU) - big_theta(MTAU - D_MTAU)) / 2
    print(f"measured Theta = {th:.6f} +/- {sig:.6f} rad  ({math.degrees(th):.3f} deg)")
    cands = [
        ("2/3 rad (empirical; equals the Koide value)", 2 / 3),
        ("pi/4: a generation direction perpendicular to a reference direction (massless)", math.pi / 4),
        ("0: a generation direction along the bisector (two equal masses)", 0.0),
        ("pi/2: equally spaced square roots (Hermite-like)", math.pi / 2),
        ("pi*7/33: nearest rational multiple of pi with denominator <= 40", math.pi * 7 / 33),
        ("pi*3/14", math.pi * 3 / 14),
        ("thermal: Boltzmann weights 1 : r : r^2 with purity 2/3", thermal_theta()),
        ("arcsin(1/phi)   [sin(2/3) = 0.6184 is close to 1/phi = 0.6180]", math.asin(1 / PHI)),
        ("arccos(pi/4)    [cos(2/3) = 0.7859 is close to pi/4 = 0.7854]", math.acos(math.pi / 4)),
    ]
    for name, val in cands:
        if val != val:
            continue
        print(f"   {val:9.6f}  {(val - th) / sig:+9.1f} sigma   {name}")


if __name__ == "__main__":
    main()
