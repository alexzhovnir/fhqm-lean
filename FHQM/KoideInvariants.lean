/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.KoideOverlap

/-!
# Koide relation in three other languages

Reformulations only; nothing here explains why the charged leptons satisfy the relation.

* **Statistics** (`koide_iff_var_eq_mean_sq`): `Q = 2/3` iff the variance of the three square
  roots equals the square of their mean (standard deviation = mean, i.e. `⟨x²⟩ = 2⟨x⟩²`).
  The same moment relation holds for the intensity of chaotic (thermal) light, `g⁽²⁾ = 2`, and for
  an exponentially distributed variable; that is an analogy, not a derivation.
* **Invariant theory** (`koide_product`): on the Koide circle the product of the three square
  roots is `M³·(√2/2·cos 3θ − 1/2)`. It depends only on the permutation-invariant angle `Θ = 3θ`
  and vanishes exactly at `Θ = π/4` (`koide_product_zero`). Empirically `Θ ≈ 2/3` for the charged
  leptons, and Brannen's neutrino hypothesis reads `Θ_ν = 2/3 + π/4`.
* **Quadratic forms** (`overlap_quadratic_form`, `silver_ratio_anisotropy`): the overlap with a
  `45°` pair is the indefinite quadratic form `cos²(π/8)·cos²α − sin²(π/8)·sin²α`, whose two
  coefficients are in the ratio `(1 + √2)²` — the square of the silver ratio.
-/

namespace FHQM

open Real

theorem koide_iff_var_eq_mean_sq {x y z : ℝ} (h : x + y + z ≠ 0) : koideQ x y z = 2 / 3 ↔
    (x ^ 2 + y ^ 2 + z ^ 2) / 3 - ((x + y + z) / 3) ^ 2 = ((x + y + z) / 3) ^ 2 := by
  have hs : 0 < (x + y + z) ^ 2 := by positivity
  rw [koideQ, div_eq_iff hs.ne']
  constructor <;> intro h' <;> linarith

theorem koide_product (θ : ℝ) :
    (1 + √2 * cos θ) * (1 + √2 * cos (θ + 2 * π / 3)) * (1 + √2 * cos (θ + 4 * π / 3)) =
      √2 / 2 * cos (3 * θ) - 1 / 2 := by
  have hw : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcs := sin_sq_add_cos_sq θ
  rw [cos_add, cos_add, cos_two_pi_div_three, sin_two_pi_div_three, cos_four_pi_div_three,
    sin_four_pi_div_three, cos_three_mul]
  linear_combination (-cos θ * √3 ^ 2 * √2 ^ 3 / 4 - √3 ^ 2 * √2 ^ 2 / 4) * hcs +
    (cos θ ^ 3 * √2 ^ 3 / 4 + cos θ ^ 2 * √2 ^ 2 / 4 - cos θ * √2 ^ 3 / 4 - √2 ^ 2 / 4) * hr +
    (cos θ ^ 3 * √2 - 3 * cos θ * √2 / 4 - 3 / 4) * hw

theorem koide_product_zero : √2 / 2 * cos (π / 4) - 1 / 2 = 0 := by
  have hw : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [cos_pi_div_four]
  linear_combination (1 / 4 : ℝ) * hw

theorem overlap_quadratic_form (α : ℝ) : overlap α (π / 4) =
    cos (π / 8) ^ 2 * cos α ^ 2 - sin (π / 8) ^ 2 * sin α ^ 2 := by
  rw [overlap, show π / 4 / 2 = π / 8 by ring, cos_add, cos_sub]
  ring

theorem cos_sq_pi_div_eight : cos (π / 8) ^ 2 = (2 + √2) / 4 := by
  have h : (0 : ℝ) ≤ 2 + √2 := by positivity
  rw [cos_pi_div_eight, div_pow, Real.sq_sqrt h]; norm_num

theorem sin_sq_pi_div_eight : sin (π / 8) ^ 2 = (2 - √2) / 4 := by
  have := sin_sq_add_cos_sq (π / 8)
  rw [cos_sq_pi_div_eight] at this
  linarith

/-- The anisotropy of the quadratic form is the square of the silver ratio `1 + √2`. -/
theorem silver_ratio_anisotropy : cos (π / 8) ^ 2 = (1 + √2) ^ 2 * sin (π / 8) ^ 2 := by
  have hw : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [cos_sq_pi_div_eight, sin_sq_pi_div_eight]
  linear_combination (√2 / 4) * hw

end FHQM
