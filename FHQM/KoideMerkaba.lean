/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.KoideAstral

/-!
# The star tetrahedron as a spinning object: the root-mass matrix as a spin-1 Hamiltonian

Let `S` be the turn by `120°` about the diagonal of the cube — the axis of the star tetrahedron
(`FHQM.FlavourMerkaba`). Then `L = (i/√3)(S − S⁻¹)` is the angular momentum of a spin 1 along that
axis (values `0, +1, −1`), and the root-mass matrix of the charged leptons is

`1 + bS + b̄S⁻¹ = α + β(1 − L²) + γL`,  `b = e^{iδ}/√2`,

with `α = 1 − (√2/2) cos δ`, `β = (3√2/2) cos δ` (a quadrupole term) and `γ = (√3·√2/2) sin δ` (a
rotation, or Zeeman, term). The matrix identity is checked numerically in
`scripts/koide_bridges.py`, section QQ; here are its three levels:

* `merkaba_level_axis`: `m = 0`, the state along the axis: `α + β = 1 + √2 cos δ` (the τ);
* `merkaba_level_plus`, `merkaba_level_minus`: `m = ±1`, the two counter-rotating states:
  `α ± γ = 1 + √2 cos(δ ∓ 2π/3)` (the muon and the electron);
* `merkaba_ellipse`: Koide's modulus `|b|² = 1/2` is the statement that the two strengths lie on
  the ellipse `β²/(9/2) + γ²/(3/2) = 1`; the phase `δ` is the angle on it.

Nothing fixes that angle. `2π/3` is written as `π − π/3`.
-/

namespace FHQM

open Real

/-- The state along the axis of the star tetrahedron (`m = 0`): the τ level. -/
theorem merkaba_level_axis (δ : ℝ) :
    1 + √2 * Real.cos δ = (1 - √2 / 2 * Real.cos δ) + 3 * √2 / 2 * Real.cos δ := by
  ring

/-- The state turning one way (`m = +1`): the muon level. -/
theorem merkaba_level_plus (δ : ℝ) :
    1 + √2 * Real.cos (δ - (π - π / 3)) =
      (1 - √2 / 2 * Real.cos δ) + √3 * √2 / 2 * Real.sin δ := by
  rw [Real.cos_sub, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  ring

/-- The state turning the other way (`m = −1`): the electron level. -/
theorem merkaba_level_minus (δ : ℝ) :
    1 + √2 * Real.cos (δ + (π - π / 3)) =
      (1 - √2 / 2 * Real.cos δ) - √3 * √2 / 2 * Real.sin δ := by
  rw [Real.cos_add, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  ring

/-- Koide's modulus as an ellipse of the two strengths. -/
theorem merkaba_ellipse (δ : ℝ) :
    (3 * √2 / 2 * Real.cos δ) ^ 2 / (9 / 2) + (√3 * √2 / 2 * Real.sin δ) ^ 2 / (3 / 2) = 1 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (Real.cos δ ^ 2 / 2 + Real.sin δ ^ 2 / 2) * h2 +
    (Real.sin δ ^ 2 * √2 ^ 2 / 6) * h3 + Real.cos_sq_add_sin_sq δ

end FHQM
