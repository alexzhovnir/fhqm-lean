import FHQM.GaussianModes
open FHQM

variable {m : ℚ × ℚ → ℝ}

example (α : ℝ) (hα : 0 < α) (d : ℕ) : gaussVol α d = (Real.pi / α) ^ ((d : ℝ) / 2) :=
  gaussVol_eq hα d
example : gaussVol 1 0 = 1 := gaussVol_zero one_pos
example : gaussVol 1 2 = Real.pi := gaussVol_one_two
example (α : ℝ) (hα : 0 < α) (d : ℕ) :
    gaussVol α (d + 1) = gaussVol α d * Real.sqrt (Real.pi / α) := gaussVol_succ hα d
example (α : ℝ) (hα : 0 < α) :
    GaussianModes α m ↔ ∀ x ∈ Lam, m (x + (0, 1)) = m x * Real.sqrt (Real.pi / α) :=
  gaussianModes_iff hα
-- the new postulate with α = 1 is logically equivalent to the old one
example : GaussianModes 1 m ↔ SStepNormalization m := canonicalModes_iff
-- d = 0 quadratures: nothing changes
example (h : GaussianModes 1 m) (x : ℚ × ℚ) (hx : x ∈ Lam) : m (x + (0, ((0 : ℕ) : ℚ))) = m x := by
  rw [h.count x hx 0, gaussVol_zero one_pos, mul_one]
example (h : LogAdditive m) (hg : GaussianModes 1 m) (hu : MinimalStep (nStep m)) :
    ∀ x ∈ Lam, m x = m 0 * phi ^ (x.1 : ℝ) * Real.pi ^ ((x.2 : ℝ) / 2) :=
  mass_law_of_modes h hg hu
-- fermion point
example (h : LogAdditive m) (hg : GaussianModes 1 m) (hu : MinimalStep (nStep m)) :
    m (1/2, 1/2) = m 0 * phi ^ (1/2 : ℝ) * Real.pi ^ (1/4 : ℝ) := by
  have := mass_law_of_modes h hg hu (1/2, 1/2) h_mem_Lam
  rw [this]; norm_num
example (α : ℝ) (hα : 0 < α) (h : LogAdditive m) (hg : GaussianModes α m)
    (hu : MinimalStep (nStep m)) :
    ∀ x ∈ Lam, m x = m 0 * phi ^ (x.1 : ℝ) * (Real.pi / α) ^ ((x.2 : ℝ) / 2) :=
  mass_law_of_modes_general hα h hg hu
example (α : ℝ) (hα : 0 < α) :
    ∃ m : ℚ × ℚ → ℝ, LogAdditive m ∧ MinimalStep (nStep m) ∧ GaussianModes α m :=
  gaussianModes_consistent hα

/-- info: 'FHQM.gaussVol_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gaussVol_eq
/-- info: 'FHQM.mass_law_of_modes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mass_law_of_modes
/-- info: 'FHQM.canonicalModes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms canonicalModes_iff
/--
info: 'FHQM.gaussianModes_consistent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms gaussianModes_consistent
