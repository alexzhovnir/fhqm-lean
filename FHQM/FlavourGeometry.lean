/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.Basic

/-!
# Polyhedral values of the solar mixing angle

Discrete flavour symmetries fix the "solar" neutrino angle `θ₁₂^ν` before charged-lepton
corrections.  The values used in the literature are angles of regular figures:

* `fib_eigen`, `fib_eigen'`: the Fibonacci matrix `!![0, 1; 1, 1]` has the orthogonal eigenvectors
  `(1, φ)` and `(φ, -1)` with eigenvalues `φ` and `-1/φ`; the mixing angle of a mass matrix of this
  form therefore has `tan θ = 1/φ` (golden-ratio mixing, type A);
* `gra_sin_sq`: for `tan θ = 1/φ`, `sin² θ = 1/(1 + φ²) = 1/(2 + φ) = (5 - √5)/10 ≈ 0.276`;
* `icosahedron_vertex_angle`: this is the angle between the icosahedron vertex `(0, 1, φ)` and the
  two-fold axis `(0, 0, 1)`;
* `grb_cos`, `grb_sin_sq`: `cos (π/5) = φ/2`, `sin² (π/5) = (3 - φ)/4 ≈ 0.345` (decagon, type B);
* `tbm_sin_sq`: the angle between a cube diagonal `(1, 1, 1)` and an edge has `cos² = 1/3`
  (tri-bimaximal value `sin² θ₁₂ = 1/3`);
* `hg_sin_sq`: `sin² (π/6) = 1/4` (hexagon).

The sum rule that turns these angles into predictions for the CP phase is evaluated in
`scripts/flavour_sumrule.py`; it is quoted from the literature, not derived here.
-/

namespace FHQM
open Real

theorem fib_eigen : (0 : ℝ) * 1 + 1 * phi = phi * 1 ∧ (1 : ℝ) * 1 + 1 * phi = phi * phi := by
  refine ⟨by ring, ?_⟩
  linear_combination -phi_sq

theorem fib_eigen' :
    (0 : ℝ) * phi + 1 * (-1) = -phi⁻¹ * phi ∧ (1 : ℝ) * phi + 1 * (-1) = -phi⁻¹ * (-1) := by
  have h : phi⁻¹ = phi - 1 :=
    inv_eq_of_mul_eq_one_right (by linear_combination phi_sq)
  constructor
  · rw [neg_mul, inv_mul_cancel₀ phi_ne_zero]; ring
  · rw [h]; ring

/-- Golden-ratio mixing, type A: `sin² θ = 1/(1 + φ²)`. -/
theorem gra_sin_sq : 1 / (1 + phi ^ 2) = 1 / (2 + phi) ∧ 1 / (2 + phi) = (5 - √5) / 10 := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hp : phi = (1 + √5) / 2 := rfl
  refine ⟨by rw [phi_sq]; ring_nf, ?_⟩
  rw [div_eq_div_iff (by have := phi_pos; positivity) (by norm_num), hp]
  linear_combination (1 / 2 : ℝ) * h5

/-- The squared cosine of the angle between `(0, 1, φ)` and the axis `(0, 0, 1)`. -/
theorem icosahedron_vertex_angle :
    ((0 : ℝ) * 0 + 1 * 0 + phi * 1) ^ 2 / ((0 ^ 2 + 1 ^ 2 + phi ^ 2) * (0 ^ 2 + 0 ^ 2 + 1 ^ 2)) =
      1 - 1 / (1 + phi ^ 2) := by
  have : (1 : ℝ) + phi ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Golden-ratio mixing, type B: `θ = π/5 = 36°`. -/
theorem grb_cos : cos (π / 5) = phi / 2 := by
  rw [cos_pi_div_five]; show (1 + √5) / 4 = (1 + √5) / 2 / 2; ring

theorem grb_sin_sq : sin (π / 5) ^ 2 = (3 - phi) / 4 := by
  rw [sin_sq, grb_cos]
  linear_combination (-1 / 4 : ℝ) * phi_sq

/-- Tri-bimaximal value: cube diagonal against a cube edge. -/
theorem tbm_sin_sq :
    ((1 : ℝ) * 1 + 1 * 0 + 1 * 0) ^ 2 / ((1 ^ 2 + 1 ^ 2 + 1 ^ 2) * (1 ^ 2 + 0 ^ 2 + 0 ^ 2)) = 1 / 3 := by
  norm_num

/-- Hexagonal mixing: `θ = π/6 = 30°`. -/
theorem hg_sin_sq : sin (π / 6) ^ 2 = 1 / 4 := by
  rw [sin_pi_div_six]; norm_num

end FHQM
