import FHQM.GoldenUnits
open FHQM

example : IsUnitIn phi (phi ^ 2) := phi_isUnit.pow 2
example : ¬ IsUnitIn phi 2 := by
  intro h
  rcases unit_norm h 2 0 (by simp) with h' | h' <;> norm_num at h'
example (u : ℝ) (h : MinimalStep u) : u = phi := eq_phi_of_minimalStep h
example : MinimalStep phi := minimalStep_phi
example (ε : ℝ) (h : IsUnitIn phi ε) (h1 : 1 < ε) : phi ≤ ε := phi_le_of_unit h h1
example (ε : ℝ) (h : IsUnitIn phi ε) (h0 : 0 < ε) : ∃ k : ℤ, ε = phi ^ k :=
  unit_pos_eq_zpow h h0
example (x : ℝ) : InZAdj (phi ^ 2) x ↔ InZAdj phi x := inZAdj_phi_sq_iff
example (u : ℝ) (h : MinimalStep u) : HyperbolicCompatible u := h.hyperbolicCompatible

/--
info: 'FHQM.eq_phi_of_minimalStep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms eq_phi_of_minimalStep
/-- info: 'FHQM.unit_pos_eq_zpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unit_pos_eq_zpow
