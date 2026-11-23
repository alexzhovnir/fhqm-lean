import FHQM.SStepFreedom
open FHQM

variable {m : ℚ × ℚ → ℝ}

example (c : ℝ) (hc : 0 < c) : LogAdditive (mModelC c) ∧ MinimalStep (nStep (mModelC c)) ∧
    ∀ x ∈ Lam, mModelC c (x + (0, 1)) = mModelC c x * Real.sqrt c := mModelC_spec hc

example (c : ℝ) (hc : 0 < c) (h : LogAdditive m)
    (hs : ∀ x ∈ Lam, m (x + (0, 1)) = m x * Real.sqrt c) (hu : MinimalStep (nStep m)) :
    ∀ x ∈ Lam, m x = m 0 * phi ^ (x.1 : ℝ) * c ^ ((x.2 : ℝ) / 2) :=
  mass_law_general hc h hs hu

-- fermion point
example (c : ℝ) (hc : 0 < c) (h : LogAdditive m)
    (hs : ∀ x ∈ Lam, m (x + (0, 1)) = m x * Real.sqrt c) (hu : MinimalStep (nStep m)) :
    m (1/2, 1/2) = m 0 * phi ^ (1/2 : ℝ) * c ^ (1/4 : ℝ) := by
  have := mass_law_general hc h hs hu (1/2, 1/2) h_mem_Lam
  rw [this]; norm_num

example (c : ℝ) (hc : 0 < c) :
    HeatStep c m ↔ ∀ x ∈ Lam, m (x + (0, 1)) = m x * Real.sqrt c := heatStep_iff hc
-- the paper's rule with c = π is exactly the axiom it is supposed to justify
example : HeatStep Real.pi m ↔ SStepNormalization m := heatStep_pi_iff
example (c : ℝ) (hc : 0 < c) :
    ∃ m : ℚ × ℚ → ℝ, LogAdditive m ∧ MinimalStep (nStep m) ∧ HeatStep c m :=
  heatStep_consistent hc
example : ∃ m m' : ℚ × ℚ → ℝ, LogAdditive m ∧ MinimalStep (nStep m) ∧
    LogAdditive m' ∧ MinimalStep (nStep m') ∧ sStep m ≠ sStep m' := sStep_not_determined

/-- info: 'FHQM.heatStep_pi_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms heatStep_pi_iff
/-- info: 'FHQM.sStep_not_determined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sStep_not_determined
/-- info: 'FHQM.mass_law_general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mass_law_general

-- the residual algebra (prop:inv) holds for any pair of bases, not only (log φ, log π)
example {ι σ : Type*} (A B : ℝ) (M : SectorModel ι σ) (i j : ι) :
    residualAB A B (M.logMassAB A B) M.n M.S i j = M.C (M.sector i) - M.C (M.sector j) :=
  residualAB_cross A B M i j
example {ι σ : Type*} (M : SectorModel ι σ) :
    M.logMassAB (Real.log phi) (Real.log Real.pi) = M.logMass := logMassAB_canonical M
/-- info: 'FHQM.residualAB_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms residualAB_cross
/-- info: 'FHQM.heatStep_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms heatStep_consistent
