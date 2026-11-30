/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.MassFunctional
import FHQM.GoldenUnits

/-!
# The mass law and its uniqueness inside the model

`core.tex`: axiom `ax:sstep`, theorems `th:pi` (as a postulate), `th:unique`.

The constant `u = φ` is **derived** (from `MinimalStep`, via `Hyperbolic` and `GoldenUnits`).
The constant `√π` per step in `S` is the postulate `SStepNormalization`. Stage C showed that
the heat kernel on the torus does **not** fix it (`FHQM.SStepFreedom`); an equivalent, physically
readable form is `GaussianModes 1` (`FHQM.GaussianModes`).
-/

namespace FHQM

/-- **Postulate** (`core.tex` `ax:sstep`): one step in `S` multiplies the mass by `√π`.
The paper's motivation (heat-kernel normalization, `th:pi`) does not fix this constant: see
`FHQM.SStepFreedom`. It remains a postulate (a normalization choice). -/
structure SStepNormalization (m : ℚ × ℚ → ℝ) : Prop where
  step : ∀ x ∈ Lam, m (x + (0, 1)) = m x * Real.sqrt Real.pi

variable {m : ℚ × ℚ → ℝ}

theorem sStep_eq (h : LogAdditive m) (hs : SStepNormalization m) :
    sStep m = Real.sqrt Real.pi := by
  have := hs.step 0 Lam.zero_mem
  rw [zero_add] at this
  rw [sStep, this, mul_div_cancel_left₀ _ h.pos0.ne']

theorem nStep_eq_phi (hu : MinimalStep (nStep m)) : nStep m = phi := eq_phi_of_minimalStep hu

/-- **Main theorem** (`core.tex`, "The mass quantisation law"), on the group `Lam`:
`m(n,S) = m₀ · φⁿ · π^{S/2}`.

Postulates used: `LogAdditive` (`ax:hom` on `Lam`), `SStepNormalization` (`ax:sstep`),
`MinimalStep` (`subsec:min-step`, which includes `lem:units`). The value `φ` is derived. -/
theorem mass_law (h : LogAdditive m) (hs : SStepNormalization m)
    (hu : MinimalStep (nStep m)) :
    ∀ x ∈ Lam, m x = m 0 * phi ^ (x.1 : ℝ) * Real.pi ^ ((x.2 : ℝ) / 2) := by
  intro x hx
  rw [h.exp_form x hx, nStep_eq_phi hu, sStep_eq h hs, Real.sqrt_eq_rpow,
    ← Real.rpow_mul Real.pi_pos.le]
  ring_nf

/-- `core.tex` `th:unique`: two functionals satisfying the postulates agree up to `m₀`. -/
theorem mass_law_unique {m' : ℚ × ℚ → ℝ} (h : LogAdditive m) (hs : SStepNormalization m)
    (hu : MinimalStep (nStep m)) (h' : LogAdditive m') (hs' : SStepNormalization m')
    (hu' : MinimalStep (nStep m')) : ∀ x ∈ Lam, m x / m' x = m 0 / m' 0 := by
  intro x hx
  rw [mass_law h hs hu x hx, mass_law h' hs' hu' x hx]
  have h0 := h'.pos0
  have : 0 < phi ^ (x.1 : ℝ) * Real.pi ^ ((x.2 : ℝ) / 2) := by
    have := phi_pos; have := Real.pi_pos; positivity
  field_simp

end FHQM
