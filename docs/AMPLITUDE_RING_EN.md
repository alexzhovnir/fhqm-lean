# The ideal Koide ring from the tree-level Compton amplitude

*An addendum to the paper, written after it was circulated (December 2026). Exact statements
with numerical and Lean checks; no mechanism for the measured phase is derived.*

## 1. Setting

The paper reads Koide's relation as a figure of Compton kinematics: an ideal triangle in
velocity space whose inscribed circle is the recoil circle of a photon of energy `mc²`. There,
only kinematics was used. This note adds the amplitude.

Take tree-level Compton scattering `γ e → γ e` in the centre-of-mass frame, all momenta in one
plane, the electron spin quantised along the normal to the plane, the photon polarised linearly
(along the normal or in the plane). Units: `m = 1`; the amplitude is `M = −e² T`. Reflection in
the plane splits the four internal states into two blocks of two; we use the block "spin up,
normal" + "spin down, in-plane" (the other block is its mirror image).

Let `u` be the scattering angle in the centre-of-mass frame, `θ` the angle in the rest frame of
the initial electron, `tan(θ/2) = tan(u/2)/√s`, `ε = (s − 1)/2` the photon energy in that frame
and `w = ω/ω′ = 1 + ε(1 − cos θ)`. Define the states at the direction `u` by turning the states
at the direction `0` about the normal (a turn by `2π` changes the sign of a one-electron state).
In this turning basis the amplitude between two directions depends only on their difference; call
it the link operator `A(u)` (a `2 × 2` matrix), and call `t(u; s) = ½ Tr A(u)` the *symbol*.

A ring of `n` equally spaced directions with these links has, for each allowed Bloch phase
`φ_k = (2k + 1)π/n`, a doublet of levels whose centre is

```
E_k = Σ_d t(2πd/n; s) · e^{−i d φ_k},        d = 0, …, n − 1.
```

The on-site term `d = 0` is the forward amplitude.

## 2. Exact statements

1. **Forward amplitude.** `T(0) = 2·𝟙` for every spin and polarisation, at every energy
   (Thomson's value), so `t(0; s) = 2`.
2. **Closed form of the symbol.**

   ```
   t(u; s) = { cos(u/2)·[(3s − 1) + (s + 1) cos u] + i·2(s + 1)·sin³(u/2)/√s } / [(s + 1) + (s − 1) cos u]
           = √w·e^{iθ/2} + (cos θ/√w)·e^{−iθ/2}.
   ```

   It satisfies `t(−u) = t(u)*` and `t(u + 2π) = −t(u)`. In the Thomson limit `s → 1` it is
   `2(cos³(u/2) + i sin³(u/2))`.
3. **The special point is a pure half-wave.** `Re t = 2 cos(u/2)` for all angles if and only if
   `(3s − 1)(s − 1) = (s + 1)²`, that is `s = 3` (photon energy `mc²` in the rest frame). Only
   there does the real part of the symbol contain the single angular momentum `±1/2`.
   (Lean: `half_wave_point`, `half_wave_unique`.)
4. **A massless level in every odd ring.** At `s = 3` the centre at the Bloch phase `π` is
   `2 + 4 Σ_{d=1}^{(n−1)/2} (−1)^d cos(πd/n) = 0` for every odd `n`; all other centres come in
   pairs of opposite sign except the pair `φ = ±π/n`, whose sum is `2n`.
   (Lean: `odd_ring_zero_three`, `odd_ring_zero_five`.)
5. **The ring of three is the ideal Koide ring.** At `s = 3`, `t(120°) = 1 + i`, and the three
   centres are

   ```
   E_k = 2·(1 + √2·cos(π/12 + 2πk/3)) = 3 + √3,  0,  3 − √3 :
   ```

   Read as `√m_k`, they have Koide's number `Σ E² / (Σ E)² = 2/3`, Brannen's phase `π/12` and one
   exactly massless state: the ideal configuration of the paper. The two branches of each doublet
   lie at `E_k ± √2`.
   (Lean: `symbol_special_point`, `act_zero_level`, `koide_from_right_angle`.)
6. **Uniqueness on the closed ring of three.** For `u = 120°`,
   `Re t = (5s − 3)/(2(s + 3))` and `Im t = 3√3 (s + 1)/(2√s (s + 3))`. The massless level
   requires `Re t = 1`, i.e. `s = 3`; Koide's relation requires `|t|² = 2`, i.e.
   `(s − 3)(17s² − 9) = 0`, whose only root above the threshold is again `s = 3`.
   (Lean: `closed_ring_zero_level`, `closed_ring_koide_factor`.)
7. **Why `45°` and `√2`.** At a right angle in the rest frame the term with `cos θ` drops out and
   `t = √(1 + ε)·e^{iπ/4}` at any energy: the phase is half the right angle because the spin is
   `1/2`. Three directions (`u = 120°`) then force `ε = 1`, hence the modulus `√2`. A spinless
   charged particle gives a real link and the phase `0`.
8. **The inscribed circle is an exceptional point.** `|A₁₂| = |A₂₁| = √w − 1/√w`,
   `A₁₂ A₂₁ = ((w − 1)²/w)·e^{−iθ}`, and

   ```
   (Tr A)² − 4 det A = (4/w)·((w − 1)² − sin²θ)·e^{−iθ}.
   ```

   The link operator has a double eigenvalue exactly where `w − 1 = sin θ`, i.e.
   `ε·tan(θ/2) = 1` — the condition that the recoil circle is inscribed in the ideal polygon. At
   the special point `A = (1 + i)/2 · [[3, −1], [1, 1]]` with the double eigenvalue `1 + i`.
   (Lean: `act_link_double_root`, `link_discriminant_factor`.)
9. **The phase as an area.** In the fixed basis the phase of the element "spin up, normal → spin
   up, normal" is minus half the area of the triangle (rest frame, centre-of-mass frame,
   scattered photon) in velocity space, whose angles are `θ`, `π − u`, `0`. At the special point
   the area is `π/6`, one of the six pieces into which the medians cut the ideal triangle, and
   the ideal phase `π/12` is half of it. (Lean: `act_spin_phase`, `act_piece_area`.)

## 3. What is not obtained

* **The measured phase.** The charged leptons have `δ = 0.2222248(63)`, not `π/12 = 0.2617994`.
  In the language of the symbol they need `t(120°) = (1 + i)·e^{iψ}` with `ψ = 2.27°`: a turn
  with no change of modulus. None of the deformations examined acts in this way:
  the closed ring of three at another energy reaches `δ = 2/9` at `s = 2.7758` with Koide's
  number `0.6544`; the hexagon of two triangles (which adds the acts by `60°` and `180°`) has the
  centres `6 ± (12/5)√3, ±(6/5)√3, ±(2/5)√3` and no lepton triple (the positive triple has
  `0.646`); the continuum of all directions has no Koide triple at all
  (`c_{±1/2} = 4 − 4/√3, 4/√3 − 2`; `c_{±3/2} = ∓(9 − 5√3)`).
* **The ring itself.** That masses should be read from a ring of three directions, and from the
  centre of each doublet rather than from its branches, is an assumption, not a derivation.
* **Beyond tree level.** Loop corrections were not computed; their natural size, `α/π`, is more
  than ten times smaller than the required turn.
* **Novelty.** Partial-wave and helicity decompositions of Compton amplitudes are textbook
  material. A limited search did not find the statements of section 2 about the point `s = 3m²`
  or a link to Brannen's phase; "not found" is not a claim of novelty.

## 4. Reproducing

```
python3 scripts/koide_bridges.py     # sections BJ, BK, BL
lake build && bash scripts/check_forbidden.sh
```

The Lean statements are in `FHQM/KoideCompton.lean` (tests in `FHQMTest/KoideCompton.lean`). The
hypotheses were written down before each computation in `docs/PREDICTIONS.md`, records 71–73 (in
Russian), including the expectations that turned out wrong.
