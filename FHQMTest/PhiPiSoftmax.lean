import FHQM.PhiPiSoftmax
open FHQM

example (a b c z : ℝ) :
    Real.exp (a * z) * phi ^ (b * z) * Real.pi ^ (c * z) =
      Real.exp ((a + b * Real.log phi + c * Real.log Real.pi) * z) := fexp_eq_exp a b c z
example (s : Finset ℕ) (a b c : ℝ) (z : ℕ → ℝ) (i : ℕ) :
    fexp a b c (z i) / ∑ j ∈ s, fexp a b c (z j) =
      Real.exp ((a + b * Real.log phi + c * Real.log Real.pi) * z i) /
        ∑ j ∈ s, Real.exp ((a + b * Real.log phi + c * Real.log Real.pi) * z j) :=
  phiPiSoftmax_eq s a b c z i

/-- info: 'FHQM.fexp_eq_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fexp_eq_exp
