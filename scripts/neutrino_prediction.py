#!/usr/bin/env python3
"""Zero-parameter test of Brannen's neutrino hypothesis (2006, not ours):

    sqrt(m_k) = M (1 + sqrt2 cos(theta + 2 pi k / 3)),   theta_nu = 2/9 + pi/12,

i.e. the neutrinos sit on the same Koide circle as the charged leptons, with the angle shifted
by exactly pi/12 (15 degrees: the point where the lightest charged-lepton mass would vanish).
One square root is then negative. The ratio dm21/dm31 follows with no free parameter.

Measured values: NuFIT 6.0 (arXiv:2410.05380, Table 1, normal ordering), checked 2026-11-23.
Standard library only.
"""
import math

DM21, D_DM21 = 7.49e-5, 0.19e-5          # eV^2
DM31_OPTIONS = {"IC24 with SK atm": (2.513e-3, 0.020e-3), "IC19 without SK atm": (2.534e-3, 0.024e-3)}


def spectrum(theta):
    x = [1 + math.sqrt(2) * math.cos(theta + 2 * math.pi * k / 3) for k in range(3)]
    return sorted(v * v for v in x)


def main():
    m = spectrum(2 / 9 + math.pi / 12)
    ratio = (m[1] ** 2 - m[0] ** 2) / (m[2] ** 2 - m[0] ** 2)
    print(f"predicted  dm21/dm31 = {ratio:.5f}")
    for label, (dm31, d31) in DM31_OPTIONS.items():
        meas = DM21 / dm31
        sig = meas * math.hypot(D_DM21 / DM21, d31 / dm31)
        print(f"measured ({label}): {meas:.5f} +/- {sig:.5f}  ->  {(ratio - meas) / sig:+.1f} sigma "
              f"({100 * (ratio / meas - 1):+.1f} %)")
    dm31 = DM31_OPTIONS["IC24 with SK atm"][0]
    scale = math.sqrt(dm31 / (m[2] ** 2 - m[0] ** 2))
    masses = [v * scale for v in m]
    print("predicted masses (eV): " + ", ".join(f"{v:.5f}" for v in masses) + f";  sum = {sum(masses):.4f} eV")
    print("for comparison, same circle with other shifts: " + ", ".join(
        f"{name}: {(s[1]**2 - s[0]**2) / (s[2]**2 - s[0]**2):.4f}"
        for name, s in (("no shift", spectrum(2 / 9)), ("pi/6", spectrum(2 / 9 + math.pi / 6)),
                        ("pi/4", spectrum(2 / 9 + math.pi / 4)))))


if __name__ == "__main__":
    main()
