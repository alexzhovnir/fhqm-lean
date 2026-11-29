/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.KoideStability

/-!
# Astral (Lobachevsky) geometry: the ideal triangle, its inscribed circle and horocycles

Along a horocycle the tangent direction turns by exactly the arc length, so in the hyperbolic plane
a length is an angle in radians with no `π`. This file records the exact numbers of one figure, the
ideal triangle with its inscribed circle, in the upper half-plane with vertices `−1`, `1`, `∞`:
the sides are the lines `x = ±1` and the unit semicircle; the inscribed circle is the Euclidean
circle with centre `(0, 2)` and radius `1`; the horocycles at `∞` are the lines `y = h`, and the
arc of `y = h` between the two sides has hyperbolic length `∫ dx / h = 2/h`.

* `incircle_tangent`: that circle touches all three sides;
* `incircle_radius`: its lowest and highest points are `y = 1` and `y = 3`, so `e^{2r} = 3` and
  `tanh r = 1/2`;
* `horocycle_arc`: the arc of `y = h` between the sides is `2/h`;
* `horocycle_arcs`: for `h = 1, 3, 9` (the far point of the circle, the near point, one diameter
  further) the arcs are `2`, `2/3`, `2/9`;
* `ideal_polygon_arc_iff`, `ideal_polygon_step_iff`: for the ideal `N`-gon, with `c = cos(π/N)`,
  the near arc is `2c/(1 + c)` and one diameter divides an arc by `(1 + c)/(1 − c)`; these equal
  `2/3` and `3` only for `c = 1/2`, i.e. `N = 3`;
* `wigner_triangle_angle`: the triangle with vertices at the Koide distance (`sinh C = 1`,
  `cosh C = √2`) from the centre has `cosh(side) = 5/2` and `cos(angle) = 5/7`.

Nothing here derives the angle: the coincidence holds for three generations only, and the Koide
distance `ln(1 + √2)` does not occur in this figure (`scripts/koide_bridges.py`, section FF).
-/

namespace FHQM

open Real

/-- The circle with centre `(0, 2)` and radius `1` touches the lines `x = ±1` (distance of the
centre from each is the radius) and the unit circle about the origin (distance of centres is the
sum of radii). -/
theorem incircle_tangent : |(0 : ℝ) - 1| = 1 ∧ |(0 : ℝ) + 1| = 1 ∧ √((0 : ℝ) ^ 2 + 2 ^ 2) = 1 + 1 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [show ((0 : ℝ) ^ 2 + 2 ^ 2) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- The hyperbolic diameter of that circle is `ln 3` (its points on the axis are `y = 1` and
`y = 3`), so `tanh r = 1/2`. -/
theorem incircle_radius : Real.tanh (Real.log 3 / 2) = 1 / 2 := by
  have h3 : Real.exp (Real.log 3 / 2) * Real.exp (Real.log 3 / 2) = 3 := by
    rw [← Real.exp_add, show Real.log 3 / 2 + Real.log 3 / 2 = Real.log 3 by ring,
      Real.exp_log (by norm_num)]
  have hpos : 0 < Real.exp (Real.log 3 / 2) := Real.exp_pos _
  have hinv : (Real.exp (Real.log 3 / 2))⁻¹ = Real.exp (Real.log 3 / 2) / 3 := by
    field_simp
    linarith
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, hinv]
  field_simp
  ring

/-- The arc of the horocycle `y = h` between the sides `x = −1` and `x = 1`. -/
theorem horocycle_arc (h : ℝ) : ∫ _ in (-1 : ℝ)..1, (1 / h) = 2 / h := by
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- The arcs through the far point of the inscribed circle, through its near point, and one
diameter further: `2`, `2/3`, `2/9`. -/
theorem horocycle_arcs :
    (∫ _ in (-1 : ℝ)..1, (1 / (1 : ℝ))) = 2 ∧ (∫ _ in (-1 : ℝ)..1, (1 / (3 : ℝ))) = 2 / 3 ∧
      (∫ _ in (-1 : ℝ)..1, (1 / (9 : ℝ))) = 2 / 9 := by
  exact ⟨by rw [horocycle_arc]; norm_num, horocycle_arc 3, horocycle_arc 9⟩

/-- In the ideal `N`-gon the near arc `2c/(1 + c)`, `c = cos(π/N)`, equals `2/3` only for
`c = 1/2`. -/
theorem ideal_polygon_arc_iff (c : ℝ) (hc : 0 ≤ c) : 2 * c / (1 + c) = 2 / 3 ↔ c = 1 / 2 := by
  have h1 : (1 + c) ≠ 0 := by positivity
  rw [div_eq_div_iff h1 (by norm_num)]
  constructor <;> intro h <;> linarith

/-- One diameter of the inscribed circle divides an arc by `(1 + c)/(1 − c)`; this is `3` only for
`c = 1/2`. -/
theorem ideal_polygon_step_iff (c : ℝ) (hc : c < 1) : (1 + c) / (1 - c) = 3 ↔ c = 1 / 2 := by
  have h1 : (1 - c) ≠ 0 := by linarith
  rw [div_eq_iff h1]
  constructor <;> intro h <;> linarith

/-- The triangle with vertices at the Koide distance from the centre, `120°` apart:
`cosh(side) = cosh² C − sinh² C · cos 120° = 5/2` for `cosh² C = 2`, `sinh² C = 1`, and the cosine
of its angle is `cosh a / (1 + cosh a) = 5/7`. -/
theorem wigner_triangle_angle :
    (2 : ℝ) - 1 * Real.cos (2 * π / 3) = 5 / 2 ∧ (5 / 2 : ℝ) / (1 + 5 / 2) = 5 / 7 := by
  refine ⟨?_, by norm_num⟩
  rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

end FHQM
