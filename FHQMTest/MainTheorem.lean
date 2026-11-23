import FHQM.MainTheorem
open FHQM

-- Hypotheses of the main theorem: none mentions `phi` or `π`-powers of `m`.
example (m : ℚ × ℚ → ℝ) (h : LogAdditive m) (hs : SStepNormalization m)
    (hu : MinimalStep (nStep m)) :
    ∀ x ∈ Lam, m x = m 0 * phi ^ (x.1 : ℝ) * Real.pi ^ ((x.2 : ℝ) / 2) :=
  mass_law h hs hu

example (m : ℚ × ℚ → ℝ) (h : LogAdditive m) (hs : SStepNormalization m)
    (hu : MinimalStep (nStep m)) :
    m (1/2, 1/2) = m 0 * phi ^ (1/2 : ℝ) * Real.pi ^ (1/4 : ℝ) := by
  have := mass_law_fer h hs hu (1/2, 1/2) ⟨⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
  rw [this]; norm_num

example (m : ℚ × ℚ → ℝ) (h : LogAdditive m) (hs : SStepNormalization m)
    (hu : MinimalStep (nStep m)) :
    ∀ x ∈ Bos, m x = m 0 * phi ^ (x.1 : ℝ) * Real.pi ^ ((x.2 : ℝ) / 2) :=
  mass_law_bos h hs hu

example (m m' : ℚ × ℚ → ℝ) (h : LogAdditive m) (hs : SStepNormalization m)
    (hu : MinimalStep (nStep m)) (h' : LogAdditive m') (hs' : SStepNormalization m')
    (hu' : MinimalStep (nStep m')) : ∀ x ∈ Lam, m x / m' x = m 0 / m' 0 :=
  mass_law_unique h hs hu h' hs' hu'

-- the postulates are jointly satisfiable
example : ∃ m : ℚ × ℚ → ℝ, LogAdditive m ∧ SStepNormalization m ∧ MinimalStep (nStep m) :=
  postulates_consistent

/-- info: 'FHQM.mass_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mass_law
/-- info: 'FHQM.mass_law_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mass_law_unique
/-- info: 'FHQM.postulates_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms postulates_consistent
