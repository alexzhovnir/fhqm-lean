import FHQM.Hyperbolic
open FHQM

example : IsHyperbolic M0 := M0_minimal.1
example : lam M0 = phi ^ 2 := lam_of_minimal M0_minimal
example (M : SL2Z) (h : MinimalEntropy M) : |tr M| = 3 := (minimal_iff_abs_tr_three M).1 h
example : ¬ IsHyperbolic ⟨!![1, 1; 0, 1], by decide⟩ := by
  simp [IsHyperbolic, tr]
example (M : SL2Z) (h : IsHyperbolic M) : 3 ≤ |tr M| := three_le_abs_tr h
example : StrictMonoOn lamPlus (Set.Ici 2) := lamPlus_strictMonoOn
example : (M0.1.map (Int.cast : ℤ → ℝ)).mulVec ![phi, 1] = phi ^ 2 • ![phi, 1] :=
  M0_eigenvector
example (M : SL2Z) (h : IsHyperbolic M) : lam M ^ 2 - |(tr M : ℝ)| * lam M + 1 = 0 :=
  lam_eigen h

/-- info: 'FHQM.lam_of_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lam_of_minimal
/--
info: 'FHQM.minimal_iff_abs_tr_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms minimal_iff_abs_tr_three
