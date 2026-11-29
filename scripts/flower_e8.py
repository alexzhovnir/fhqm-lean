#!/usr/bin/env python3
"""E8 from four copies of the hexagonal lattice (the lattice of the Flower of Life).

Construction (Conway & Sloane, "Sphere Packings, Lattices and Groups", ch. 7): Eisenstein
integers a + b*w (w a cube root of unity) form the hexagonal lattice; theta = w - conj(w) = sqrt(-3)
and E/theta E is the field of three elements. Take quadruples of Eisenstein integers whose
residues form a word of the tetracode, the code {(s, s+t, s+2t, t)} over that field. With the
norm (2/3) * sum |x_i|^2 this is the lattice E8.

Checked here by enumeration: numbers of vectors of the first three norms (240, 2160, 6720 = the
theta series of E8), evenness, determinant 1. Lean counterpart: FHQM/FlowerE8.lean.
For context: the densest packings proved so far (literature, not re-derived here).

Standard library only.
"""
import math
from collections import Counter
from itertools import product


def eis_norm(a, b):
    return a * a - a * b + b * b


def main():
    code = {(s % 3, (s + t) % 3, (s + 2 * t) % 3, t % 3) for s in range(3) for t in range(3)}
    weights = sorted(sum(1 for c in w if c) for w in code)
    dual = all(sum(x * y for x, y in zip(u, v)) % 3 == 0 for u in code for v in code)
    print(f"tetracode: {len(code)} words, weights {weights}, self-orthogonal: {dual}")

    # Eisenstein integers of norm <= 9, grouped by residue (a + b) mod 3
    elems = [(a, b) for a in range(-4, 5) for b in range(-4, 5) if eis_norm(a, b) <= 9]
    by_res = {r: [(eis_norm(a, b)) for a, b in elems if (a + b) % 3 == r] for r in range(3)}
    units = [e for e in elems if eis_norm(*e) == 1]
    print(f"Eisenstein integers of norm <= 9: {len(elems)};  units: {len(units)} (six around one);"
          f"  residues of the units: {sorted((a + b) % 3 for a, b in units)}")

    shells = Counter()
    for word in code:
        lists = [Counter(by_res[c]) for c in word]
        # convolution of the four norm distributions, truncated at 9
        acc = Counter({0: 1})
        for cnt in lists:
            nxt = Counter()
            for n1, k1 in acc.items():
                for n2, k2 in cnt.items():
                    if n1 + n2 <= 9:
                        nxt[n1 + n2] += k1 * k2
            acc = nxt
        shells.update(acc)
    print("vectors by norm sum |x_i|^2 (scaled norm = 2/3 of it):")
    for n in sorted(shells):
        print(f"   {n} (scaled {2 * n / 3:g}): {shells[n]}")
    assert all(n % 3 == 0 for n in shells), "evenness fails"
    assert (shells[3], shells[6], shells[9]) == (240, 2160, 6720)
    print("   -> only norms divisible by 3 occur (even lattice); 240, 2160, 6720 are the first"
          " coefficients of the theta series of E8")
    print("   shortest vectors: 4*6 = 24 of the form (sqrt(-3)*unit, 0, 0, 0) and 8*27 = 216 lifts"
          " of the eight non-zero words")
    # determinant: Gram determinant of E (basis 1, w) is 3/4; index of the lattice in E^4 is 81/9
    det = (3 / 4) ** 4 * (81 // len(code)) ** 2 * (2 / 3) ** 8
    print(f"   determinant: (3/4)^4 * 9^2 * (2/3)^8 = {det:g}  (unimodular)")
    print("   an even unimodular lattice of rank 8 is E8.")

    print("\ndensest packings (from the literature):")
    rows = [(2, "hexagonal (Flower of Life)", 6, math.pi / math.sqrt(12), "Thue 1890, Fejes Toth 1940"),
            (3, "face-centred cubic", 12, math.pi / math.sqrt(18), "Kepler's conjecture; Hales 1998/2014"),
            (8, "E8", 240, math.pi ** 4 / 384, "Viazovska 2016"),
            (24, "Leech lattice", 196560, math.pi ** 12 / math.factorial(12),
             "Cohn, Kumar, Miller, Radchenko, Viazovska 2016")]
    for dim, name, kiss, dens, who in rows:
        print(f"   dimension {dim:2d}: {name:27s} neighbours {kiss:6d}, density {dens:.6f}   ({who})")
    print("   (the hexagonal lattice is also the two-dimensional slice of the construction above:"
          " E8 = 4 x hexagonal + tetracode)")


if __name__ == "__main__":
    main()
