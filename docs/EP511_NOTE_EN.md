# A line of exceptional points in tree-level Compton scattering, and the 511 keV / 90° point

*Short note, December 2026. Status labels: **[Lean]** machine-checked in this repository;
**[exact]** derived and checked by computer algebra; **[numerical]**; **[literature]** from search
results only. Nothing here concerns lepton masses.*

## Claim

Take tree-level Compton scattering `γ e → γ e` (`m = 1`), electron spin quantised along the normal
to the scattering plane, photon polarisations normal (`N`) and in-plane (`P`). Reflection in the
plane splits the `4 × 4` helicity matrix into two mirror `2 × 2` blocks; one block connects
`(spin up, N)` and `(spin down, P)` **[exact]**. Turn the outgoing states back by the scattering angle
about the normal (the frame that co-rotates with the photon) and call the result `A`:

```
A(u; s) = diag(e^{iu/2}, e^{−iu/2}) · T_block(0 → u; s).
```

1. **Line of exceptional points [exact; Lean for the discriminant].** In the rest frame of the
   initial electron, with photon energy `ε = ω/m` and scattering angle `θ`, `A` has a double
   eigenvalue exactly on the curve

   ```
   ε · tan(θ/2) = 1      ( equivalently  w − 1 = sin θ,  w = ω/ω′ ),
   ```

   and there it is **not diagonalisable** (a Jordan block) for every `ε > 0`, `0 < θ < π`.
   Lean: `FHQM/ComptonExact.lean`, `link_discriminant`, `link_jordan`.
2. **The 511 keV point [Lean].** At `ε = 1` (photon energy equal to the electron mass, i.e. an
   annihilation photon) the curve gives `θ = 90°` (`120°` in the centre-of-mass frame; scattered
   photon `255.5 keV`), and, starting from the Feynman rules (gamma matrices, spinors, both pole
   terms),

   ```
   A = ((1 + i)/2) · [[3, −1], [1, 1]],      (A − (1 + i))² = 0,   A ≠ (1 + i)·1 .
   ```

   Lean: `link_matrix`, `link_jordan_feynman` (no `sorry`, no extra axioms). The single
   eigenvector is the equal-weight state `((up, N) + (down, P))/√2`.

3. **The same line is Lobachevsky's angle of parallelism [exact; it is the hypothesis of
   `link_jordan`].** Let `y` be the rapidity of the electron in the centre-of-mass frame
   (`sinh y = (s − 1)/(2√s)`, a distance in the hyperbolic velocity space) and `u` the
   centre-of-mass scattering angle. The line is

   ```
   u/2 = Π(y),        tan Π(y) = 1/sinh y        (Lobachevsky's angle of parallelism),
   ```

   because `(r² − 1)² sin²(u/2) = 4 r² cos²(u/2)` with `r = √s` is `sinh y · tan(u/2) = 1`. At
   511 keV: `sinh y = 1/√3`, `Π = 60°`, `u = 120°`. Checked numerically on 400 points of the line
   (`< 3·10⁻¹⁶`). The angle of parallelism is familiar in relativity (aberration of light), so this
   is a reformulation, not a new effect. Equivalently (**[Lean]** `ep_line_tangency`):
   `E · sin(u/2) = 1`, `E = cosh y` — **the geodesic joining the incoming and outgoing photon
   directions is tangent to the circle of radius `y` on which the electron velocities lie**
   (checked in the hyperboloid model to `5·10⁻¹⁶`). At 511 keV that circle is the inscribed circle of
   the ideal triangle of the three directions `0°, 120°, 240°` (radius `ln √3`). Why the degeneracy
   of the amplitude coincides with tangency is not explained here; the two conditions are the same
   equation.

## What is and is not observable (record 96 of `PREDICTIONS.md`; `scripts/ep_observables.py`)

Expectations were written down before the computation.

* **Cross-sections do not see it [numerical].** The singular values of the block are `2.288` and
  `0.874` (distinct). The Klein–Nishina linear-polarisation asymmetry at 511 keV peaks at `81.7°`
  (`0.692`); at `90°` it is `2/3` and the cross-section has non-zero slope. Nothing marks the point.
* **It is a statement about relative phases [numerical].** The discriminant vanishes only in the
  co-rotating frame: turning the spin frame by `0°, 30°, 60°, 120°` gives `|disc| = 8.26, 6.40,
  4.27, 0`. The rotation is a relative phase between the two states of the block, so the degeneracy
  could only show up in interference of `(up, N)` with `(down, P)`, i.e. in correlations of the
  transverse electron spin with photon linear polarisation at `45°`. Those correlations were not
  computed in record 96; record 97 does it by full process tomography: from probabilities with
  **unentangled** input and output states only (six electron-spin states × six photon
  polarisations) the block is recovered up to a global phase (error `10⁻¹⁵`) and
  `R ≡ (A₁₁ − A₂₂)/A₂₁ = 2` exactly — the exceptional point is `R = ±2`. Without transverse electron
  spin, or without `45°`/circular photon polarisation, the rank drops from `256` to `64` and `R`
  cannot be recovered. In the fixed lab frame `R = −2.5 − 2.598i`. So: measurable in principle,
  with a polarised electron and full spin–polarisation tomography.
* **Repetition [numerical].** For `n` identical steps, `(A/λ₀)ⁿ = 1 + nN` grows linearly at the
  point and exponentially nearby (`u = 100°`: `0.37, 2.4, 11, 271` at `n = 1, 5, 10, 20`). No
  physical process repeating the same step on one electron–photon pair is known to us.

So the point is an exact property of the amplitude in a natural frame, **not** a single-scattering
effect and not a basis for a sensor.

* **Annihilation-photon pairs [numerical].** With the electron spin averaged, the photon
  polarisation map at the point is diagonalisable (eigenvalues `0, 0, 0.438, 4.562`; the two zeros
  are the Klein–Nishina factor `2 cos θ` at `90°`, present at every energy). The PET
  perpendicular/parallel ratio peaks at `81.66°` (`2.836`) and is `2.600` at `90°`. The point plays
  no role for unpolarised targets.

## Remarks after the computation (not predictions)

The ratio of the two singular values at the 511 keV point is `(√5 + 1)/(√5 − 1) = φ² = 2.618…`
(`φ` the golden ratio), because the integer matrix `[[3, −1], [1, 1]]` has singular values
`√5 ± 1`. Along the whole line the ratio varies (`1.200, 1.505, 2.030, 2.618, 2.030, 1.505, 1.200`
at `ε = 0.1, 0.25, 0.5, 1, 2, 4, 10`): `φ²` is its maximum, at 511 keV, and the ratio is symmetric
under `ε ↔ 1/ε` (on the line, `θ ↔ π − θ`). Both were noticed after the computation (record 97); record 98 then
derived the closed form

```
ρ + 1/ρ = 2 + 4ε²(ε² + 1)/((ε + 1)²(ε⁴ + 1)) = 2 + 4x/((x + 2)(x² − 2)),   x = ε + 1/ε ≥ 2,
```

which depends on `ε` only through `x = ε + 1/ε` (hence the symmetry) and is largest, `3`, at `ε = 1`;
`ρ + 1/ρ = 3` means `ρ = φ²`. **[Lean]** `epRatio_symm`, `epRatio_le_three`, `epRatio_one`,
`golden_sq_add_inv` prove these properties of the closed form; that the closed form is the
singular-value ratio is **[exact]** (sympy) and numerical (`2·10⁻¹⁵`). The eigenvalue on the line is
`λ = 2(ε² + i)/(ε² + 1)`. No physical meaning is claimed for `φ`.

## Related work [literature]

**Closest work.** M. Blasone, S. De Siena, G. Lambiase, B. Micciola, K. Simonov, "Characterizing
entanglement dynamics in QED scattering processes", arXiv:2604.10136 (April 2026), model tree-level
QED processes at fixed momenta as maps on the helicity states, iterate them, and discuss
exceptional points (defective `2 × 2` blocks, the `n λⁿ⁻¹` term) in detail for fermion–fermion
scattering. For Compton scattering they report oscillating iterations and no conservation of
maximal entanglement; the full text (searched for "Compton", "Jordan", "defective",
"exceptional") does not mention a defective point of the Compton map. Their helicity states follow Jacob and Wick with
`D(φ, θ, −φ)`; for scattering in a plane (`φ = 0`) the outgoing states are the incoming ones turned
by the scattering angle about the normal, the same identification as our co-rotating frame.
**[numerical, record 100; `scripts/ep_jacob_wick.py`]** Built in their basis (`RR, RL, LR, LL`;
photon = particle `a`, electron = particle `b` with the Jacob–Wick second-particle phase), the
Compton map at `s = 3`, `u = 120°` is real and exactly

```
M = ½ · [[3, −1, 1, −1], [1, 1, 3, 1], [1, −3, 1, −1], [1, 1, 1, 3]],
```

with eigenvalues `1 ± i`, each of algebraic multiplicity 2 and geometric multiplicity 1 — two
Jordan blocks; the same holds at every tested point of `μ · tan(u/2) = 1`
(`μ = 0.2, 0.5, 1/√3, 1, 2, 5`) and fails off it. Phases that depend on helicity in the same way for
incoming and outgoing states are a similarity and cannot change this; direction-dependent phases
vanish at `φ = 0`. So the line is present in their framework, in their variables `(θ, μ)`.
**[Lean]** For this matrix: with `q(x) = x² − 2x + 2 = (x − (1 + i))(x − (1 − i))` (irreducible
over `ℚ`), `q(M) ≠ 0` and `q(M)² = 0` (`jwN_ne`, `jwN_sq`, `jwMap_factor` in
`FHQM/ComptonExact.lean`). Hence the minimal polynomial of `M` is `q²`, of degree 4, and over `ℂ`
each of `1 ± i` carries exactly one Jordan block of size 2. That `M` *is* the Compton map in their
basis is numerical (the Dirac equation for every spinor is checked inside the script).
Our contribution relative to theirs would be this
line, its Lean proof at 511 keV, and the geometric forms above.

Exceptional points and the square-root splitting near them are standard (W. D. Heiss,
arXiv:1210.7536; review arXiv:2609.01239). Defective Jones matrices are known in polarisation
optics. Two broad searches found no description of an exceptional point in the Compton amplitude;
that is not evidence that none exists. The 511 keV / near-90° configuration is used in Compton
polarimetry of annihilation photons (e.g. arXiv:2611.09738, arXiv:2604.25034).

## Reproduce

```
lake build FHQM.ComptonExact                 # Lean statements
python3 scripts/compton_ring_symbolic.py     # exact closed forms (sympy), item 2.x
python3 scripts/ep_observables.py            # record 96 (numpy)
python3 scripts/ep_continuations.py          # records 97-98 (numpy)
python3 scripts/ep_jacob_wick.py             # record 100: the map in the Jacob-Wick helicity basis
```
