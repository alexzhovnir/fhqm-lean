import FHQM.MassFunctional
open FHQM

example (m : ℚ × ℚ → ℝ) (h : LogAdditive m) :
    m (1/2, 3/2) = m 0 * nStep m ^ ((1/2 : ℚ) : ℝ) * sStep m ^ ((3/2 : ℚ) : ℝ) :=
  h.exp_form (1/2, 3/2) (by rw [mem_Lam]; exact ⟨⟨1, by norm_num⟩, ⟨-1, by norm_num⟩⟩)

/-- Concrete model `m(n,S) = 5 · 2ⁿ · 7^S`. -/
noncomputable def mEx (x : ℚ × ℚ) : ℝ := 5 * (2:ℝ) ^ (x.1 : ℝ) * (7:ℝ) ^ (x.2 : ℝ)

theorem mEx_logAdditive : LogAdditive mEx :=
  LogAdditive.of_rep (by norm_num) (by norm_num) (by norm_num)
    (fun x _ => rfl)

example : nStep mEx = 2 :=
  (mEx_logAdditive.exp_form_unique (by norm_num) (by norm_num) (by norm_num)
    (fun x _ => rfl)).2.1.symm

/-- info: 'FHQM.LogAdditive.exp_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LogAdditive.exp_form
/--
info: 'FHQM.LogAdditive.exp_form_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms LogAdditive.exp_form_unique

-- fermion point (1/2, 3/2) with the concrete model
example : mEx (1/2, 3/2) = mEx 0 * nStep mEx ^ ((1/2 : ℚ) : ℝ) * sStep mEx ^ ((3/2 : ℚ) : ℝ) :=
  mEx_logAdditive.exp_form _ (Fer_subset_Lam ⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩⟩)
