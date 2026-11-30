import FHQM.KoideDesign
open FHQM

-- three points 120° apart average like the whole circle (for degree ≤ 2): a circular 2-design
example (θ : ℝ) : Real.cos θ + Real.cos (θ + 2 * Real.pi / 3) + Real.cos (θ + 4 * Real.pi / 3) = 0 :=
  design_sum θ
example (θ : ℝ) : Real.cos θ ^ 2 + Real.cos (θ + 2 * Real.pi / 3) ^ 2 +
    Real.cos (θ + 4 * Real.pi / 3) ^ 2 = 3 / 2 := design_sum_sq θ
-- the massless point of the Koide circle: square roots (3 + √3)/2, 0, (3 - √3)/2
example : 1 + Real.sqrt 2 * Real.cos (Real.pi / 12) = (3 + Real.sqrt 3) / 2 ∧
    1 + Real.sqrt 2 * Real.cos (Real.pi / 12 + 4 * Real.pi / 3) = (3 - Real.sqrt 3) / 2 :=
  koide_boundary_values
-- the extreme values 1 + √2 and 1 - √2 multiply to -1: a unit of ℤ[√2] and its conjugate
example : (1 + Real.sqrt 2) * (1 - Real.sqrt 2) = -1 := silver_unit
example (φ : ℝ) : 1 - Real.sqrt 2 ≤ 1 + Real.sqrt 2 * Real.cos φ ∧
    1 + Real.sqrt 2 * Real.cos φ ≤ 1 + Real.sqrt 2 := koide_range φ

/-- info: 'FHQM.koide_boundary_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms koide_boundary_values
