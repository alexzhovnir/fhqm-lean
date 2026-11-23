import FHQM.KoideOverlap
open FHQM

-- product of two overlaps = constant + cosine of the doubled angle
example (α δ : ℝ) : Real.cos (α + δ / 2) * Real.cos (α - δ / 2) =
    (Real.cos δ + Real.cos (2 * α)) / 2 := overlap_product α δ
-- with reference directions 45° apart this is exactly the Koide form
example (α : ℝ) : 1 + Real.sqrt 2 * Real.cos (2 * α) =
    2 * Real.sqrt 2 * (Real.cos (α + Real.pi / 8) * Real.cos (α - Real.pi / 8)) :=
  koide_factorized α
-- three directions 60° apart, two reference directions at angle δ: Koide ⇔ cos² δ = 1/2 (δ = 45°)
example (α δ : ℝ) (h : Real.cos δ ≠ 0) :
    koideQ (overlap α δ) (overlap (α + Real.pi / 3) δ) (overlap (α + 2 * Real.pi / 3) δ) = 2 / 3 ↔
      Real.cos δ ^ 2 = 1 / 2 := overlap_koide_iff α δ h
-- a mass vanishes exactly when a generation direction is perpendicular to a reference direction
example (α δ : ℝ) (h : Real.cos (α + δ / 2) = 0) : overlap α δ = 0 := by
  simp [overlap, h]

/-- info: 'FHQM.overlap_koide_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms overlap_koide_iff
