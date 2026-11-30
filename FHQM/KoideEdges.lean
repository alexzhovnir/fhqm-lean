/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.KoideRational
import FHQM.KoideExtremal

/-!
# Three rotating edges of a tetrahedron: Koide's number on average

Take three unit vectors on a cone around an axis: the same vector turned about the axis by three
angles. With `c` the squared cosine of the angle between a vector and the axis, the scalar product
of two of them is `c + (1 − c) cos x`, `x` being the difference of the turning angles. The
eigenvalues of the `3 × 3` matrix of scalar products have mean `1`, and their Koide number is
`(1 + 2 g²)/3` averaged over the three pairs.

* `cone_square_integral`: the mean of `g²` over a full turn is `c² + (1 − c)²/2`;
* `cone_average_iff`: this mean is `1/2` exactly for `c = 0` (vectors in a plane) and `c = 2/3`
  (the angle between the axis of a regular tetrahedron and its edge);
* `cone_koide_average_iff`: hence the averaged Koide number is `2/3` exactly in these two cases.

* `koide_circle_unit`, `koide_circle_arc`: the circle at the Koide distance `ln(1 + √2)` has
  `sinh = 1`, so an arc of it has the same length (in the unit of the Lobachevsky plane) as its
  angle in radians: the Brannen angle is a length.

This is a statement about an average over the rotation, valid for three dimensions only; it does
not fix the Brannen angle (`scripts/koide_bridges.py`, section AE).
-/

namespace FHQM

open Real

/-- The square of the scalar product of two unit vectors on a cone, integrated over a full turn. -/
theorem cone_square_integral (c : ℝ) :
    ∫ x in (0 : ℝ)..(2 * π), (c + (1 - c) * Real.cos x) ^ 2 =
      2 * π * (c ^ 2 + (1 - c) ^ 2 / 2) := by
  have h : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * π),
      HasDerivAt
        (fun x => c ^ 2 * x + 2 * c * (1 - c) * Real.sin x +
          (1 - c) ^ 2 / 2 * (x + Real.sin x * Real.cos x))
        ((c + (1 - c) * Real.cos x) ^ 2) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => c ^ 2 * x) (c ^ 2 * 1) x :=
      (hasDerivAt_id' x).const_mul (c ^ 2)
    have h2 : HasDerivAt (fun x : ℝ => 2 * c * (1 - c) * Real.sin x)
        (2 * c * (1 - c) * Real.cos x) x :=
      (Real.hasDerivAt_sin x).const_mul (2 * c * (1 - c))
    have h3 : HasDerivAt (fun x : ℝ => Real.sin x * Real.cos x)
        (Real.cos x * Real.cos x + Real.sin x * (-Real.sin x)) x :=
      (Real.hasDerivAt_sin x).mul (Real.hasDerivAt_cos x)
    have h4 : HasDerivAt (fun x : ℝ => x + Real.sin x * Real.cos x)
        (1 + (Real.cos x * Real.cos x + Real.sin x * (-Real.sin x))) x :=
      (hasDerivAt_id' x).add h3
    have h5 : HasDerivAt (fun x : ℝ => (1 - c) ^ 2 / 2 * (x + Real.sin x * Real.cos x))
        ((1 - c) ^ 2 / 2 * (1 + (Real.cos x * Real.cos x + Real.sin x * (-Real.sin x)))) x :=
      h4.const_mul ((1 - c) ^ 2 / 2)
    have h6 : HasDerivAt
        (fun x => c ^ 2 * x + 2 * c * (1 - c) * Real.sin x +
          (1 - c) ^ 2 / 2 * (x + Real.sin x * Real.cos x))
        (c ^ 2 * 1 + 2 * c * (1 - c) * Real.cos x +
          (1 - c) ^ 2 / 2 * (1 + (Real.cos x * Real.cos x + Real.sin x * (-Real.sin x)))) x :=
      (h1.add h2).add h5
    have e : c ^ 2 * 1 + 2 * c * (1 - c) * Real.cos x +
          (1 - c) ^ 2 / 2 * (1 + (Real.cos x * Real.cos x + Real.sin x * (-Real.sin x))) =
        (c + (1 - c) * Real.cos x) ^ 2 := by
      linear_combination (-(1 - c) ^ 2 / 2) * Real.sin_sq_add_cos_sq x
    rw [e] at h6
    exact h6
  have hc : Continuous fun x : ℝ => (c + (1 - c) * Real.cos x) ^ 2 :=
    (continuous_const.add (continuous_const.mul Real.continuous_cos)).pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (hc.intervalIntegrable _ _)]
  simp only [Real.sin_two_pi, Real.sin_zero]
  ring

/-- The mean square scalar product equals `1/2` only for vectors in a plane (`c = 0`) and for the
edge of a regular tetrahedron seen from its axis (`c = 2/3`). -/
theorem cone_average_iff (c : ℝ) : c ^ 2 + (1 - c) ^ 2 / 2 = 1 / 2 ↔ c = 0 ∨ c = 2 / 3 := by
  constructor
  · intro h
    have h0 : c * (3 * c - 2) = 0 := by linear_combination 2 * h
    rcases mul_eq_zero.mp h0 with h1 | h1
    · left; exact h1
    · right; linarith
  · rintro (rfl | rfl) <;> norm_num

/-- The Koide number of the matrix of scalar products, averaged over the rotation, is `2/3` exactly
for `c = 0` and `c = 2/3`. -/
theorem cone_koide_average_iff (c : ℝ) :
    (1 + 2 * (c ^ 2 + (1 - c) ^ 2 / 2)) / 3 = 2 / 3 ↔ c = 0 ∨ c = 2 / 3 := by
  rw [← cone_average_iff]
  constructor <;> intro h <;> linarith

/-- The circle at the Koide distance has `sinh = 1`: its circumference is `2π`. -/
theorem koide_circle_unit : Real.sinh (Real.log (1 + √2)) = 1 := by
  rw [← koide_distance, Real.sinh_arsinh]

/-- On that circle the length of an arc, `sinh(radius) · angle`, equals the angle. -/
theorem koide_circle_arc (θ : ℝ) : Real.sinh (Real.log (1 + √2)) * θ = θ := by
  rw [koide_circle_unit, one_mul]

end FHQM
