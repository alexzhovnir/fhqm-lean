/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.SStepFreedom

/-!
# `S` as a count of Gaussian quadratures

A physically readable replacement for the bare postulate "the step in `S` is `√π`".

`gaussVol α d = ∫_{ℝ^d} e^{-α|x|²} dx = (π/α)^{d/2}` is the volume of a `d`-dimensional Gaussian
of weight `α`.

**New postulate** `GaussianModes α m` (introduced by this formalization; it is *not* in `fhuft`,
whose closest ideas are the Gaussian-integral remarks in `torus_spectral_law.tex` and
`FORMULAS_E8_SYMMETRIES.md`): adding `d` units of `S` multiplies the mass by `gaussVol α d`,
i.e. `S` counts real Gaussian quadratures of weight `α`.

Results:
* `gaussianModes_iff`: the postulate says exactly that the `S`-step is `√(π/α)`;
* `canonicalModes_iff`: for the canonical weight `α = 1` it is **logically equivalent** to the
  old postulate `SStepNormalization`. Nothing is derived from nothing: the gain is the
  interpretation, and that the whole freedom is now the single parameter `α`;
* `mass_law_of_modes`: `m = m₀ · φⁿ · π^{S/2}` from `GaussianModes 1`;
* `mass_law_of_modes_general`: `m = m₀ · φⁿ · (π/α)^{S/2}` for any weight.

Why `α = 1` is canonical: see `FHQM.CoherentStates` (vacuum overlap of coherent states in the
Fock representation is `e^{-|z|²}`, and its phase-space volume is `π = gaussVol 1 2`, i.e. `π`
per complex mode = two quadratures; this also explains the exponent `S/2`).

Limits of the interpretation: "number of quadratures" is literal for integer `S`; half-integer
(fermion) values are reached by log-additivity, as before.
-/

namespace FHQM

open Real

variable {m : ℚ × ℚ → ℝ}

/-- Volume of the `d`-dimensional Gaussian of weight `α`: `∫_{ℝ^d} e^{-α|x|²} dx`. -/
noncomputable def gaussVol (α : ℝ) (d : ℕ) : ℝ :=
  ∫ v : EuclideanSpace ℝ (Fin d), Real.exp (-α * ‖v‖ ^ 2)

theorem gaussVol_eq {α : ℝ} (hα : 0 < α) (d : ℕ) : gaussVol α d = (π / α) ^ ((d : ℝ) / 2) := by
  unfold gaussVol
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hα]
  simp

theorem gaussVol_zero {α : ℝ} (hα : 0 < α) : gaussVol α 0 = 1 := by
  rw [gaussVol_eq hα]; simp

theorem gaussVol_one_two : gaussVol 1 2 = π := by
  rw [gaussVol_eq one_pos]; norm_num

theorem gaussVol_succ {α : ℝ} (hα : 0 < α) (d : ℕ) :
    gaussVol α (d + 1) = gaussVol α d * Real.sqrt (π / α) := by
  have hp : 0 < π / α := by positivity
  rw [gaussVol_eq hα, gaussVol_eq hα, Real.sqrt_eq_rpow, ← Real.rpow_add hp]
  congr 1
  push_cast
  ring

theorem gaussVol_one {α : ℝ} (hα : 0 < α) : gaussVol α 1 = Real.sqrt (π / α) := by
  have := gaussVol_succ hα 0
  simpa [gaussVol_zero hα] using this

/-- **Postulate** (new, not in `fhuft`): `S` counts real Gaussian quadratures of weight `α`;
adding `d` units of `S` multiplies the mass by the Gaussian volume `gaussVol α d`.
The canonical weight is `α = 1` (see `FHQM.CoherentStates`). -/
structure GaussianModes (α : ℝ) (m : ℚ × ℚ → ℝ) : Prop where
  count : ∀ x ∈ Lam, ∀ d : ℕ, m (x + (0, (d : ℚ))) = m x * gaussVol α d

theorem natS_mem_Lam (d : ℕ) : ((0 : ℚ), (d : ℚ)) ∈ Lam :=
  ⟨⟨0, by simp⟩, ⟨-(d : ℤ), by push_cast; ring⟩⟩

/-- `GaussianModes α` says exactly that the step in `S` is `√(π/α)`. -/
theorem gaussianModes_iff {α : ℝ} (hα : 0 < α) :
    GaussianModes α m ↔ ∀ x ∈ Lam, m (x + (0, 1)) = m x * Real.sqrt (π / α) := by
  constructor
  · intro h x hx
    have h1 := h.count x hx 1
    rw [gaussVol_one hα] at h1
    simpa using h1
  · intro hstep
    refine ⟨fun x hx d => ?_⟩
    induction d with
    | zero =>
      have e0 : x + (0, ((0 : ℕ) : ℚ)) = x := by ext <;> simp
      rw [e0, gaussVol_zero hα, mul_one]
    | succ d ih =>
      have hmem : x + (0, (d : ℚ)) ∈ Lam := Lam.add_mem hx (natS_mem_Lam d)
      have e : x + (0, ((d + 1 : ℕ) : ℚ)) = x + (0, (d : ℚ)) + (0, 1) := by
        ext
        · simp
        · simp; ring
      rw [e, hstep _ hmem, ih, gaussVol_succ hα]
      ring

/-- With the canonical weight `α = 1` the new postulate is equivalent to `ax:sstep`. -/
theorem canonicalModes_iff : GaussianModes 1 m ↔ SStepNormalization m :=
  (gaussianModes_iff one_pos).trans
    ⟨fun h => ⟨by simpa using h⟩, fun h => by simpa using h.step⟩

/-- The mass law from the quadrature postulate with canonical weight. -/
theorem mass_law_of_modes (h : LogAdditive m) (hg : GaussianModes 1 m)
    (hu : MinimalStep (nStep m)) :
    ∀ x ∈ Lam, m x = m 0 * phi ^ (x.1 : ℝ) * π ^ ((x.2 : ℝ) / 2) :=
  mass_law h (canonicalModes_iff.1 hg) hu

/-- The mass law for an arbitrary Gaussian weight `α`: the base of the `S`-power is `π/α`. -/
theorem mass_law_of_modes_general {α : ℝ} (hα : 0 < α) (h : LogAdditive m)
    (hg : GaussianModes α m) (hu : MinimalStep (nStep m)) :
    ∀ x ∈ Lam, m x = m 0 * phi ^ (x.1 : ℝ) * (π / α) ^ ((x.2 : ℝ) / 2) :=
  mass_law_general (by positivity) h ((gaussianModes_iff hα).1 hg) hu

theorem gaussianModes_consistent {α : ℝ} (hα : 0 < α) :
    ∃ m : ℚ × ℚ → ℝ, LogAdditive m ∧ MinimalStep (nStep m) ∧ GaussianModes α m := by
  have hp : 0 < π / α := by positivity
  exact ⟨mModelC (π / α), (mModelC_spec hp).1, (mModelC_spec hp).2.1,
    (gaussianModes_iff hα).2 (mModelC_spec hp).2.2⟩

end FHQM
