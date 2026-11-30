/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.KoideEdges

/-!
# A rule that repeats: three exact statements

* `modular_axis_not_koide`: a line of the hyperbolic plane that is preserved by a composition of
  reflections in the sides of the ideal triangle and of its symmetries (an element of the modular
  group) has its two ends at the roots of an integer quadratic form `A t² + B t + C`. Seen from
  the three vertices, its three products are proportional to the integers `A`, `C`, `A + B + C`
  (`scripts/koide_bridges.py`, section AJ, S1). Koide's relation for this triple reads
  `3(B² − 4AC) = (2A + B + 2C)²`, and it has only the zero solution: no such line is a Koide line.
* `step_commutator`: a contraction by `N` and a shift by `s` do not commute; going "shift back,
  contract, shift, expand" moves a point by `−s(1 − 1/N)`. For `s = 1` this is the loop value
  `(N − 1)/N`, for `s = 1/N` the angle `(N − 1)/N²`.
* `period_three_parameter`, `period_three_le`: the quadratic map `z ↦ z² + c` having the three
  numbers `cos(δ + 2πk/3)` as a cycle of length three has
  `c = −29/16 + (3√3/8)u − (27/16)u²` with `u = ± cot 3δ` (checked numerically, section AJ, S9);
  this equals `−7/4 − (27/16)(u − √3/9)²`, so `c ≤ −7/4`, the value at which a cycle of length
  three is born.

* `rational_line_not_koide`: the same for a line with rational ends, i.e. for any rational multiple
  `t·(a, b, c)` of an integer triple: tripling and rational horocycle shifts applied to the sides of
  the ideal triangle never give a Koide line.
* `unit_kick_golden`, `golden_inverse`, `doppler_three`: the numbers of the physical reading of the
  canonical loop (section AK). A unit kick by the field of a light wave gives the rapidity
  `2 ln φ` (`cosh = (φ² + φ⁻²)/2 = 3/2`, the distance between two points of contact of the inscribed
  circle); a Doppler factor `3` is the speed `4/5`.

None of this fixes the Brannen angle.
-/

namespace FHQM

/-- Koide's relation for the triple `(A, C, A + B + C)` of values of an integer quadratic form at
the three vertices has only the zero solution. -/
theorem modular_axis_not_koide (A B C : ℤ)
    (h : 3 * (B ^ 2 - 4 * A * C) = (2 * A + B + 2 * C) ^ 2) : A = 0 ∧ B = 0 ∧ C = 0 := by
  have h2 : 2 * (A ^ 2 + C ^ 2 + (A + B + C) ^ 2
      - 4 * (A * C + C * (A + B + C) + (A + B + C) * A)) = 0 := by
    linear_combination h
  have h3 : A ^ 2 + C ^ 2 + (A + B + C) ^ 2
      - 4 * (A * C + C * (A + B + C) + (A + B + C) * A) = 0 := by
    rcases mul_eq_zero.mp h2 with h4 | h4
    · norm_num at h4
    · exact h4
  have h5 : A ^ 2 + C ^ 2 + (A + B + C) ^ 2 =
      4 * (A * C + C * (A + B + C) + (A + B + C) * A) := sub_eq_zero.mp h3
  obtain ⟨hA, hC, hS⟩ := koide_no_integer_solution A C (A + B + C) h5
  exact ⟨hA, by linarith, hC⟩

/-- A line with rational ends is never a Koide line: for a rational multiple `t·(a, b, c)` of an
integer triple the relation forces `a = b = c = 0`. -/
theorem rational_line_not_koide (a b c : ℤ) (t : ℚ) (ht : t ≠ 0)
    (h : 3 * ((t * b) ^ 2 - 4 * (t * a) * (t * c)) = (2 * (t * a) + t * b + 2 * (t * c)) ^ 2) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h1 : t ^ 2 * (3 * ((b : ℚ) ^ 2 - 4 * a * c) - (2 * a + b + 2 * c) ^ 2) = 0 := by
    linear_combination h
  have h2 : 3 * ((b : ℚ) ^ 2 - 4 * a * c) - (2 * a + b + 2 * c) ^ 2 = 0 :=
    (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 ht)
  have h4 : 3 * ((b : ℚ) ^ 2 - 4 * a * c) = (2 * a + b + 2 * c) ^ 2 := sub_eq_zero.mp h2
  have h5 : 3 * (b ^ 2 - 4 * a * c) = (2 * a + b + 2 * c) ^ 2 := by exact_mod_cast h4
  exact modular_axis_not_koide a b c h5

/-- The golden ratio `φ = (1 + √5)/2` and its inverse `(√5 − 1)/2`. -/
theorem golden_inverse : (1 + √5) / 2 * ((√5 - 1) / 2) = 1 := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 4 : ℝ) * h5

/-- `φ² + φ⁻² = 3`: the rapidity `2 ln φ` has `cosh = 3/2` (a unit kick of light from rest; the
distance between two points of contact of the inscribed circle of the ideal triangle). -/
theorem unit_kick_golden : ((1 + √5) / 2) ^ 2 + ((√5 - 1) / 2) ^ 2 = 3 := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 2 : ℝ) * h5

/-- A Doppler factor `3` (rapidity `ln 3`) is the speed `4/5`. -/
theorem doppler_three : ((3 : ℝ) - 1 / 3) / (3 + 1 / 3) = 4 / 5 := by norm_num

/-- The commutator of a contraction by `N` and a shift by `s` is a shift by `−s(1 − 1/N)`. -/
theorem step_commutator (N s z : ℝ) (hN : N ≠ 0) : (N * (z - s) + s) / N = z - s * (1 - 1 / N) := by
  field_simp
  ring

/-- The parameter of the quadratic map with a cycle of length three, written as a square. -/
theorem period_three_parameter (u : ℝ) :
    -29 / 16 + 3 * √3 / 8 * u - 27 / 16 * u ^ 2 = -7 / 4 - 27 / 16 * (u - √3 / 9) ^ 2 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 48 : ℝ) * h3

/-- Hence the parameter never exceeds `−7/4`, where the cycle of length three is born. -/
theorem period_three_le (u : ℝ) : -29 / 16 + 3 * √3 / 8 * u - 27 / 16 * u ^ 2 ≤ -7 / 4 := by
  rw [period_three_parameter]
  nlinarith [sq_nonneg (u - √3 / 9)]

end FHQM
