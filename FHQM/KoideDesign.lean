/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.KoideInvariants

/-!
# Three generations as a design on the circle; the silver unit

* `design_sum`, `design_sum_sq`: three points `120°` apart average every trigonometric polynomial
  of degree `≤ 2` exactly like the whole circle (a circular 2-design; the vertices of the
  Platonic solids have the analogous property on the sphere). Hence the Koide relation for
  three masses is the statement that the *wave* `x(φ) = a (1 + √2 cos φ)` on the circle has
  `⟨x²⟩ = 2⟨x⟩²`, sampled at three points.
* `koide_range`, `silver_unit`: on the Koide circle `√m / mean` ranges over
  `[1 - √2, 1 + √2]`; the endpoints multiply to `-1`: the fundamental unit `1 + √2` of `ℤ[√2]`
  (the silver ratio) and its conjugate — the counterpart of `φ` in `FHQM.GoldenUnits`.
* `koide_boundary_values`: at the massless point `θ = π/12` the three square roots are
  `(3 + √3)/2`, `0`, `(3 - √3)/2` (in units of the mean).
-/

namespace FHQM

open Real

theorem design_sum (θ : ℝ) : cos θ + cos (θ + 2 * π / 3) + cos (θ + 4 * π / 3) = 0 := by
  rw [cos_add, cos_add, cos_two_pi_div_three, sin_two_pi_div_three, cos_four_pi_div_three,
    sin_four_pi_div_three]
  ring

theorem design_sum_sq (θ : ℝ) :
    cos θ ^ 2 + cos (θ + 2 * π / 3) ^ 2 + cos (θ + 4 * π / 3) ^ 2 = 3 / 2 := by
  have hr : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcs := sin_sq_add_cos_sq θ
  rw [cos_add, cos_add, cos_two_pi_div_three, sin_two_pi_div_three, cos_four_pi_div_three,
    sin_four_pi_div_three]
  linear_combination (sin θ ^ 2 / 2) * hr + (3 / 2 : ℝ) * hcs

theorem cos_pi_div_twelve : cos (π / 12) = √2 * (1 + √3) / 4 := by
  rw [show π / 12 = π / 3 - π / 4 by ring, cos_sub, cos_pi_div_three, sin_pi_div_three,
    cos_pi_div_four, sin_pi_div_four]
  ring

theorem sin_pi_div_twelve : sin (π / 12) = √2 * (√3 - 1) / 4 := by
  rw [show π / 12 = π / 3 - π / 4 by ring, sin_sub, cos_pi_div_three, sin_pi_div_three,
    cos_pi_div_four, sin_pi_div_four]
  ring

theorem koide_boundary_values :
    1 + √2 * cos (π / 12) = (3 + √3) / 2 ∧
      1 + √2 * cos (π / 12 + 4 * π / 3) = (3 - √3) / 2 := by
  have hw : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · rw [cos_pi_div_twelve]
    linear_combination ((1 + √3) / 4) * hw
  · rw [cos_add, cos_four_pi_div_three, sin_four_pi_div_three, cos_pi_div_twelve, sin_pi_div_twelve]
    linear_combination ((√3 ^ 2 - 2 * √3 - 1) / 8) * hw + (1 / 4 : ℝ) * hr

theorem silver_unit : (1 + √2) * (1 - √2) = -1 := by
  have hw : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination -hw

theorem koide_range (φ : ℝ) : 1 - √2 ≤ 1 + √2 * cos φ ∧ 1 + √2 * cos φ ≤ 1 + √2 := by
  have hs : 0 ≤ (√2 : ℝ) := Real.sqrt_nonneg 2
  have h1 := neg_one_le_cos φ
  have h2 := cos_le_one φ
  constructor <;> nlinarith

end FHQM
