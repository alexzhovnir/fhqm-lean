/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.Basic

/-!
# Minimal hyperbolic symmetry

`core.tex`, axiom `ax:hyper` and proposition `prop:min-entropy`.

For hyperbolic `M ∈ SL(2,ℤ)` (`|tr M| > 2`) the spectral radius is
`λ₊(|tr M|) = (t + √(t² - 4)) / 2`, strictly increasing in `t ≥ 2`. Minimal topological
entropy `log λ₊` is therefore attained exactly at `|tr M| = 3`, where `λ₊ = φ²`.

Not formalized (not needed for the chain): finiteness of conjugacy classes at fixed trace.
-/

namespace FHQM

/-- `SL(2,ℤ)`. -/
abbrev SL2Z := Matrix.SpecialLinearGroup (Fin 2) ℤ

/-- Trace of `M ∈ SL(2,ℤ)`. -/
def tr (M : SL2Z) : ℤ := M 0 0 + M 1 1

/-- `M` is hyperbolic: `|tr M| > 2`. -/
def IsHyperbolic (M : SL2Z) : Prop := 2 < |tr M|

theorem three_le_abs_tr {M : SL2Z} (h : IsHyperbolic M) : 3 ≤ |tr M| := by
  unfold IsHyperbolic at h; omega

/-- Larger root of `λ² - tλ + 1`. -/
noncomputable def lamPlus (t : ℝ) : ℝ := (t + Real.sqrt (t ^ 2 - 4)) / 2

theorem lamPlus_strictMonoOn : StrictMonoOn lamPlus (Set.Ici 2) := by
  intro s hs t ht hst
  simp only [Set.mem_Ici] at hs ht
  unfold lamPlus
  have : Real.sqrt (s ^ 2 - 4) ≤ Real.sqrt (t ^ 2 - 4) := Real.sqrt_le_sqrt (by nlinarith)
  linarith

/-- Spectral radius of `M` (for hyperbolic `M`). -/
noncomputable def lam (M : SL2Z) : ℝ := lamPlus |(tr M : ℝ)|

theorem abs_tr_real_ge_three {M : SL2Z} (h : IsHyperbolic M) : (3 : ℝ) ≤ |(tr M : ℝ)| := by
  have := three_le_abs_tr h
  rw [← Int.cast_abs]; exact_mod_cast this

/-- `lam M` is a root of the characteristic polynomial `λ² - |tr M| λ + 1`. -/
theorem lam_eigen {M : SL2Z} (h : IsHyperbolic M) :
    lam M ^ 2 - |(tr M : ℝ)| * lam M + 1 = 0 := by
  have h3 := abs_tr_real_ge_three h
  set t := |(tr M : ℝ)|
  have hr : Real.sqrt (t ^ 2 - 4) ^ 2 = t ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  unfold lam lamPlus
  linear_combination hr / 4

/-- Minimal topological entropy among hyperbolic elements. -/
def MinimalEntropy (M : SL2Z) : Prop :=
  IsHyperbolic M ∧ ∀ M', IsHyperbolic M' → lam M ≤ lam M'

/-- The cat map `!![2,1;1,1]`. -/
def M0 : SL2Z := ⟨!![2, 1; 1, 1], by decide⟩

theorem tr_M0 : tr M0 = 3 := by decide

theorem lam_mono {M M' : SL2Z} (h : IsHyperbolic M) (h' : IsHyperbolic M')
    (hle : |tr M| ≤ |tr M'|) : lam M ≤ lam M' := by
  apply lamPlus_strictMonoOn.monotoneOn
  · simp only [Set.mem_Ici]; linarith [abs_tr_real_ge_three h]
  · simp only [Set.mem_Ici]; linarith [abs_tr_real_ge_three h']
  · rw [← Int.cast_abs, ← Int.cast_abs]; exact_mod_cast hle

theorem lamPlus_three : lamPlus 3 = phi ^ 2 := by
  rw [phi_sq]
  unfold lamPlus phi Real.goldenRatio
  norm_num
  ring

theorem lam_eq_of_abs_tr {M : SL2Z} (h : |tr M| = 3) : lam M = phi ^ 2 := by
  unfold lam
  rw [← Int.cast_abs, h]; push_cast; exact lamPlus_three

theorem minimal_iff_abs_tr_three (M : SL2Z) : MinimalEntropy M ↔ |tr M| = 3 := by
  constructor
  · rintro ⟨hM, hmin⟩
    have h3 := three_le_abs_tr hM
    by_contra hne
    have hlt : (3 : ℝ) < |(tr M : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast (lt_of_le_of_ne h3 (Ne.symm hne))
    have hM0 : IsHyperbolic M0 := by unfold IsHyperbolic; rw [tr_M0]; decide
    have := hmin M0 hM0
    have hs := lamPlus_strictMonoOn (a := 3) (b := |(tr M : ℝ)|)
      (by simp only [Set.mem_Ici]; norm_num) (by simp only [Set.mem_Ici]; linarith) hlt
    have e : lam M0 = lamPlus 3 := by unfold lam; rw [tr_M0]; norm_num
    rw [e] at this
    unfold lam at this
    linarith
  · intro h
    have hM : IsHyperbolic M := by unfold IsHyperbolic; rw [h]; decide
    exact ⟨hM, fun M' hM' => lam_mono hM hM' (by rw [h]; exact three_le_abs_tr hM')⟩

theorem M0_minimal : MinimalEntropy M0 := (minimal_iff_abs_tr_three M0).2 (by rw [tr_M0]; decide)

theorem lam_of_minimal {M : SL2Z} (h : MinimalEntropy M) : lam M = phi ^ 2 :=
  lam_eq_of_abs_tr ((minimal_iff_abs_tr_three M).1 h)

/-- `(φ, 1)` is an eigenvector of the cat map with eigenvalue `φ²`. -/
theorem M0_eigenvector :
    (M0.1.map (Int.cast : ℤ → ℝ)).mulVec ![phi, 1] = phi ^ 2 • ![phi, 1] := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  ext i
  fin_cases i
  · simp [M0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (-(1 : ℝ) / 4) * hs
  · simp [M0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end FHQM
