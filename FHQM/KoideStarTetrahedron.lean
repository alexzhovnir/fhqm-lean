/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.KoideIdealTriangle

/-!
# The star tetrahedron as a spinning object: the root-mass matrix as a spin-1 Hamiltonian

Let `S` be the turn by `120°` about the diagonal of the cube — the axis of the star tetrahedron
(`FHQM.FlavourStarTetrahedron`). Then `L = (i/√3)(S − S⁻¹)` is the angular momentum of a spin 1 along that
axis (values `0, +1, −1`), and the root-mass matrix of the charged leptons is

`1 + bS + b̄S⁻¹ = α + β(1 − L²) + γL`,  `b = e^{iδ}/√2`,

with `α = 1 − (√2/2) cos δ`, `β = (3√2/2) cos δ` (a quadrupole term) and `γ = (√3·√2/2) sin δ` (a
rotation, or Zeeman, term). The matrix identity is checked numerically in
`scripts/koide_bridges.py`, section QQ; here are its three levels:

* `startet_level_axis`: `m = 0`, the state along the axis: `α + β = 1 + √2 cos δ` (the τ);
* `startet_level_plus`, `startet_level_minus`: `m = ±1`, the two counter-rotating states:
  `α ± γ = 1 + √2 cos(δ ∓ 2π/3)` (the muon and the electron);
* `startet_ellipse`: Koide's modulus `|b|² = 1/2` is the statement that the two strengths lie on
  the ellipse `β²/(9/2) + γ²/(3/2) = 1`; the phase `δ` is the angle on it.

Nothing fixes that angle. `2π/3` is written as `π − π/3`.
-/

namespace FHQM

open Real

/-- The state along the axis of the star tetrahedron (`m = 0`): the τ level. -/
theorem startet_level_axis (δ : ℝ) :
    1 + √2 * Real.cos δ = (1 - √2 / 2 * Real.cos δ) + 3 * √2 / 2 * Real.cos δ := by
  ring

/-- The state turning one way (`m = +1`): the muon level. -/
theorem startet_level_plus (δ : ℝ) :
    1 + √2 * Real.cos (δ - (π - π / 3)) =
      (1 - √2 / 2 * Real.cos δ) + √3 * √2 / 2 * Real.sin δ := by
  rw [Real.cos_sub, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  ring

/-- The state turning the other way (`m = −1`): the electron level. -/
theorem startet_level_minus (δ : ℝ) :
    1 + √2 * Real.cos (δ + (π - π / 3)) =
      (1 - √2 / 2 * Real.cos δ) - √3 * √2 / 2 * Real.sin δ := by
  rw [Real.cos_add, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  ring

/-- Koide's modulus as an ellipse of the two strengths. -/
theorem startet_ellipse (δ : ℝ) :
    (3 * √2 / 2 * Real.cos δ) ^ 2 / (9 / 2) + (√3 * √2 / 2 * Real.sin δ) ^ 2 / (3 / 2) = 1 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (Real.cos δ ^ 2 / 2 + Real.sin δ ^ 2 / 2) * h2 +
    (Real.sin δ ^ 2 * √2 ^ 2 / 6) * h3 + Real.cos_sq_add_sin_sq δ

/-! ## Deeper: the second tetrahedron, neutrinos, Thomas precession (pass 42) -/

/-- When the angle vanishes (the lepton line aimed at a vertex of the second tetrahedron) the two
counter-rotating levels coincide: the muon and the electron would have equal masses. -/
theorem startet_degenerate :
    (1 - √2 / 2 * Real.cos 0) + √3 * √2 / 2 * Real.sin 0 =
      (1 - √2 / 2 * Real.cos 0) - √3 * √2 / 2 * Real.sin 0 := by
  simp

/-- **Neutrinos in the same language.** A real symmetric (Majorana) matrix has no rotation term;
the doublet is split by a rhombic term instead. For the silver texture `(0, √2 − 1, √2 + 1)` the
centre `c` of the doublet and the rhombic strength `E` are both `(√2 − 1)/2` — the lightest state
is massless because the splitting equals the centre — and `D = √2 + 1 − c`. -/
theorem neutrino_spin_one :
    (√2 - 1) / 2 - (√2 - 1) / 2 = (0 : ℝ) ∧ (√2 - 1) / 2 + (√2 - 1) / 2 = √2 - 1 ∧
      (√2 - 1) / 2 + (√2 + 1 - (√2 - 1) / 2) = √2 + 1 := by
  refine ⟨by ring, by ring, by ring⟩

/-- **Thomas precession and Doppler factor.** `cosh x − 1` (Thomas precession per unit orbital
angle at rapidity `x`) equals `e^{−x}` (the Doppler factor) exactly when `sinh x = 1` — the Koide
rapidity. Both are then `√2 − 1`. -/
theorem thomas_doppler_iff (x : ℝ) : Real.cosh x - 1 = Real.exp (-x) ↔ Real.sinh x = 1 := by
  rw [Real.cosh_eq, Real.sinh_eq]
  constructor <;> intro h <;> linarith

/-! ## Self-duality (pass 43) -/

/-- **The two tetrahedra are the two senses of rotation.** Swapping the two tetrahedra of the star
(a half-turn about an axis across its axis) sends `S` to `S⁻¹`, i.e. `δ` to `−δ`; the level of the
state turning one way at `−δ` is the level of the state turning the other way at `δ`. So the swap
exchanges the roles of the muon and the electron, and a matrix invariant under it (`δ = 0`) has
them equal (`startet_degenerate`). -/
theorem startet_duality (δ : ℝ) :
    1 + √2 * Real.cos (-δ - (π - π / 3)) = 1 + √2 * Real.cos (δ + (π - π / 3)) := by
  rw [show -δ - (π - π / 3) = -(δ + (π - π / 3)) by ring, Real.cos_neg]

/-- **Koide's relation as a balance.** For a unit vector at `45°` to the axis the weight of the
part along the axis is `cos²(π/4) = 1/2`, equal to the weight `sin²(π/4) = 1/2` of the two
rotating parts together. -/
theorem startet_balance : Real.cos (π / 4) ^ 2 = 1 / 2 ∧ Real.sin (π / 4) ^ 2 = 1 / 2 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
  constructor <;> linear_combination (1 / 4 : ℝ) * h2

/-! ## The speeds one third and two thirds (pass 45) -/

/-- At one third of the speed of light the squared Doppler factor `(1 + v)/(1 − v)` is `2`: the
Doppler factor is `√2`, Koide's modulus. At one half it is `3`. -/
theorem doppler_third_half :
    ((1 : ℝ) + 1 / 3) / (1 - 1 / 3) = 2 ∧ ((1 : ℝ) + 1 / 2) / (1 - 1 / 2) = 3 := by
  constructor <;> norm_num

/-- Relativistic addition of the speeds `1/3` and `2/3`: the correction term is their product
`2/9`, and the sum is `9/11`. For the pair `1/N`, `(N − 1)/N` the correction is `(N − 1)/N²`. -/
theorem velocity_addition_thirds (N : ℝ) (hN : N ≠ 0) :
    (1 / 3 : ℝ) * (2 / 3) = 2 / 9 ∧ ((1 : ℝ) / 3 + 2 / 3) / (1 + 1 / 3 * (2 / 3)) = 9 / 11 ∧
      1 / N * ((N - 1) / N) = (N - 1) / N ^ 2 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  field_simp

end FHQM
