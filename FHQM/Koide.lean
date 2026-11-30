/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.Basic

/-!
# Geometry of the Koide relation

For the charged leptons, with `x, y, z = √mₑ, √m_μ, √m_τ`, the quantity
`Q = (x² + y² + z²) / (x + y + z)²` equals `2/3` to about six parts in a million (Y. Koide, 1981).
The relation is empirical and unexplained; nothing about its physical origin is claimed here.

Proved here (pure geometry in `ℝ³`):
* `koide_ge_third`, `koide_le_one`: `1/3 ≤ Q ≤ 1`; `1/3` for equal masses, `1` for a single mass,
  and `2/3` is exactly the midpoint;
* `koide_iff_equal_split`: `Q = 2/3` iff the part of `(x,y,z)` along the diagonal `(1,1,1)` has the
  same length as the part orthogonal to it;
* `koide_iff_angle`: `Q = 2/3` iff `(x,y,z)` makes an angle of `π/4` with the diagonal of the cube
  (the three-fold axis that permutes the three generations);
* `brannen_koide`: the three-fold symmetric form `xₖ = M (1 + √2 cos(θ + 2πk/3))` satisfies
  `Q = 2/3` for **every** `θ`. (Empirically `θ ≈ 2/9`; that value is not explained either.)

Numerical check with errors: `scripts/koide_check.py`.
-/

namespace FHQM

open Real

/-- Koide's quantity for the square roots `x, y, z` of three masses. -/
noncomputable def koideQ (x y z : ℝ) : ℝ := (x ^ 2 + y ^ 2 + z ^ 2) / (x + y + z) ^ 2

variable {x y z : ℝ}

theorem koide_ge_third (h : x + y + z ≠ 0) : 1 / 3 ≤ koideQ x y z := by
  have hs : 0 < (x + y + z) ^ 2 := by positivity
  rw [koideQ, le_div_iff₀ hs]
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]

theorem koide_le_one (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : 0 < x + y + z) :
    koideQ x y z ≤ 1 := by
  have hs : 0 < (x + y + z) ^ 2 := by positivity
  rw [koideQ, div_le_one hs]
  nlinarith [mul_nonneg hx hy, mul_nonneg hy hz, mul_nonneg hx hz]

/-- `Q = 2/3` iff the component along `(1,1,1)` and the orthogonal component have equal
squared length. -/
theorem koide_iff_equal_split (h : x + y + z ≠ 0) : koideQ x y z = 2 / 3 ↔
    (x + y + z) ^ 2 / 3 = (x ^ 2 + y ^ 2 + z ^ 2) - (x + y + z) ^ 2 / 3 := by
  have hs : 0 < (x + y + z) ^ 2 := by positivity
  rw [koideQ, div_eq_iff hs.ne']
  constructor <;> intro h' <;> linarith

/-- `Q = 2/3` iff the vector of square roots of the masses makes an angle of `π/4` with the
diagonal `(1,1,1)`. -/
theorem koide_iff_angle (h : 0 < x + y + z) : koideQ x y z = 2 / 3 ↔
    (x + y + z) / (√3 * √(x ^ 2 + y ^ 2 + z ^ 2)) = cos (π / 4) := by
  have hs : 0 < (x + y + z) ^ 2 := by positivity
  have hn : 0 < x ^ 2 + y ^ 2 + z ^ 2 := by
    nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]
  have hd : 0 < √3 * √(x ^ 2 + y ^ 2 + z ^ 2) :=
    mul_pos (Real.sqrt_pos.2 (by norm_num)) (Real.sqrt_pos.2 hn)
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnn : √(x ^ 2 + y ^ 2 + z ^ 2) ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := Real.sq_sqrt hn.le
  rw [cos_pi_div_four, ← sq_eq_sq₀ (div_pos h hd).le (by positivity), div_pow, mul_pow, h3, hnn,
    div_pow, h2, koideQ, div_eq_iff hs.ne', div_eq_div_iff (by positivity) (by norm_num)]
  constructor <;> intro h' <;> linarith

theorem cos_two_pi_div_three : cos (2 * π / 3) = -1 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]; ring

theorem sin_two_pi_div_three : sin (2 * π / 3) = √3 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]

theorem cos_four_pi_div_three : cos (4 * π / 3) = -1 / 2 := by
  rw [show 4 * π / 3 = π / 3 + π by ring, cos_add_pi, cos_pi_div_three]; ring

theorem sin_four_pi_div_three : sin (4 * π / 3) = -(√3 / 2) := by
  rw [show 4 * π / 3 = π / 3 + π by ring, sin_add_pi, sin_pi_div_three]

/-- The three-fold symmetric parametrization satisfies the Koide relation for every angle. -/
theorem brannen_koide (M θ : ℝ) (hM : M ≠ 0) :
    koideQ (M * (1 + √2 * cos θ)) (M * (1 + √2 * cos (θ + 2 * π / 3)))
      (M * (1 + √2 * cos (θ + 4 * π / 3))) = 2 / 3 := by
  have hw : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcs := sin_sq_add_cos_sq θ
  rw [cos_add, cos_add, cos_two_pi_div_three, sin_two_pi_div_three, cos_four_pi_div_three,
    sin_four_pi_div_three]
  have hsum : M * (1 + √2 * cos θ) + M * (1 + √2 * (cos θ * (-1 / 2) - sin θ * (√3 / 2))) +
      M * (1 + √2 * (cos θ * (-1 / 2) - sin θ * -(√3 / 2))) = 3 * M := by ring
  have h9 : (3 * M) ^ 2 ≠ 0 := by positivity
  rw [koideQ, hsum, div_eq_iff h9]
  linear_combination M ^ 2 * (3 / 2 * cos θ ^ 2 + √3 ^ 2 / 2 * sin θ ^ 2) * hw +
    M ^ 2 * sin θ ^ 2 * hr + 3 * M ^ 2 * hcs

end FHQM
