import FHQM.KoideInvariants
open FHQM

-- statistics: Koide ⇔ variance of the square roots equals the square of their mean
example (x y z : ℝ) (h : x + y + z ≠ 0) : koideQ x y z = 2 / 3 ↔
    (x ^ 2 + y ^ 2 + z ^ 2) / 3 - ((x + y + z) / 3) ^ 2 = ((x + y + z) / 3) ^ 2 :=
  koide_iff_var_eq_mean_sq h
-- the product of the three square roots depends only on the invariant angle 3θ
example (θ : ℝ) :
    (1 + Real.sqrt 2 * Real.cos θ) * (1 + Real.sqrt 2 * Real.cos (θ + 2 * Real.pi / 3)) *
      (1 + Real.sqrt 2 * Real.cos (θ + 4 * Real.pi / 3)) =
    Real.sqrt 2 / 2 * Real.cos (3 * θ) - 1 / 2 := koide_product θ
-- it vanishes exactly at 3θ = π/4
example : Real.sqrt 2 / 2 * Real.cos (Real.pi / 4) - 1 / 2 = 0 := koide_product_zero
-- in the invariant angle, Brannen's neutrino shift is exactly the boundary angle π/4
example : 3 * ((2 : ℝ) / 9 + Real.pi / 12) = 2 / 3 + Real.pi / 4 := by ring
-- the quadratic form behind the overlap picture has anisotropy (1 + √2)²: the silver ratio
example (α : ℝ) : overlap α (Real.pi / 4) =
    Real.cos (Real.pi / 8) ^ 2 * Real.cos α ^ 2 - Real.sin (Real.pi / 8) ^ 2 * Real.sin α ^ 2 :=
  overlap_quadratic_form α
example : Real.cos (Real.pi / 8) ^ 2 = (1 + Real.sqrt 2) ^ 2 * Real.sin (Real.pi / 8) ^ 2 :=
  silver_ratio_anisotropy

/-- info: 'FHQM.koide_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms koide_product
