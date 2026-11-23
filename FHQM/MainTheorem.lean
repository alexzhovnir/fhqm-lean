/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.Uniqueness

/-!
# FHQM mass quantization law — final form

For a mass functional `m` satisfying the postulates
* `LogAdditive m` — `core.tex` `ax:hom`, on the group `Lam = ℤ² ∪ ((½,½) + ℤ²)`;
* `SStepNormalization m` — `ax:sstep` (`√π` per step in `S`);
* `MinimalStep (nStep m)` — `subsec:min-step` + `lem:units` (the `n`-step is the minimal unit
  `> 1` of `ℤ[λ₊(M)]` for a minimal-entropy hyperbolic `M ∈ SL(2,ℤ)`),

we have `m(n,S) = m₀ · φⁿ · π^{S/2}` for bosons `(n,S) ∈ L` and fermions `(n,S) ∈ (ℤ+½)²`,
the law is unique up to `m₀`, and the postulates are jointly satisfiable.
-/

namespace FHQM

variable {m : ℚ × ℚ → ℝ}

theorem mass_law_bos (h : LogAdditive m) (hs : SStepNormalization m)
    (hu : MinimalStep (nStep m)) :
    ∀ x ∈ Bos, m x = m 0 * phi ^ (x.1 : ℝ) * Real.pi ^ ((x.2 : ℝ) / 2) :=
  fun x hx => mass_law h hs hu x (Bos_subset_Lam hx)

theorem mass_law_fer (h : LogAdditive m) (hs : SStepNormalization m)
    (hu : MinimalStep (nStep m)) :
    ∀ x ∈ Fer, m x = m 0 * phi ^ (x.1 : ℝ) * Real.pi ^ ((x.2 : ℝ) / 2) :=
  fun x hx => mass_law h hs hu x (Fer_subset_Lam hx)

/-- The model `m(n,S) = φⁿ · (√π)^S`. -/
noncomputable def mModel (x : ℚ × ℚ) : ℝ :=
  1 * phi ^ (x.1 : ℝ) * Real.sqrt Real.pi ^ (x.2 : ℝ)

/-- The postulates are consistent: `mModel` satisfies all of them. -/
theorem postulates_consistent :
    ∃ m : ℚ × ℚ → ℝ, LogAdditive m ∧ SStepNormalization m ∧ MinimalStep (nStep m) := by
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hla : LogAdditive mModel :=
    LogAdditive.of_rep one_pos phi_pos hsp (fun _ _ => rfl)
  refine ⟨mModel, hla, ⟨fun x _ => ?_⟩, ?_⟩
  · simp only [mModel, Prod.fst_add, Prod.snd_add, Rat.cast_add, Rat.cast_zero, Rat.cast_one,
      add_zero]
    rw [Real.rpow_add hsp, Real.rpow_one]; ring
  · have : nStep mModel = phi := by simp [nStep, mModel]
    rw [this]; exact minimalStep_phi

end FHQM
