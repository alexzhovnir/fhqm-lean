/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.Hyperbolic
import FHQM.Lattice

/-!
# Sectors, calibration and gauge invariants

`core.tex`: `def:gauge-shift`, `cor:gauge-inv`, `th:gauge-equiv`, `lem:scheme`, `prop:inv`,
`subsec:calib-refs`. All statements are at a fixed scale `μ` (RG running is out of scope).

Log-mass model: `log mᵢ = log m₀ + nᵢ log φ + (Sᵢ/2) log π + C_{σ(i)}`.

Proven: residuals `R_ij` (in-sector zero, cross-sector `C_σ - C_τ`, cocycle), reference
shifts and scheme changes are absorbed by recalibration, calibration formulas.

Discrepancy with `core.tex` `th:gauge-equiv`: the linear part `T ∈ SL(2,ℤ)` is **not**
absorbed by recalibrating `m₀, C_σ` (`sl2_not_absorbable`); only the translation part is
(`shiftRef_logMass`).
-/

namespace FHQM

/-- A particle spectrum: quantum numbers, sector assignment, calibration constants. -/
structure SectorModel (ι σ : Type*) where
  n : ι → ℚ
  S : ι → ℚ
  sector : ι → σ
  logm0 : ℝ
  C : σ → ℝ

variable {ι σ : Type*}

namespace SectorModel

/-- `log mᵢ = log m₀ + nᵢ log φ + (Sᵢ/2) log π + C_{σ(i)}`. -/
noncomputable def logMass (M : SectorModel ι σ) (i : ι) : ℝ :=
  M.logm0 + (M.n i : ℝ) * Real.log phi + (M.S i : ℝ) / 2 * Real.log Real.pi + M.C (M.sector i)

/-- Reference shift `(n,S) ↦ (n,S) - (n_ref, S_ref)` with recalibrated `m₀`
(`def:gauge-shift`). -/
noncomputable def shiftRef (M : SectorModel ι σ) (nr Sr : ℚ) : SectorModel ι σ where
  n i := M.n i - nr
  S i := M.S i - Sr
  sector := M.sector
  logm0 := M.logm0 + (nr : ℝ) * Real.log phi + (Sr : ℝ) / 2 * Real.log Real.pi
  C := M.C

/-- One-sector model with integer quantum numbers. -/
def ofInt (nS : ι → ℤ × ℤ) (logm0 : ℝ) (C : Unit → ℝ) : SectorModel ι Unit where
  n i := (nS i).1
  S i := (nS i).2
  sector _ := ()
  logm0 := logm0
  C := C

end SectorModel

open SectorModel

/-- `R_ij` of `core.tex` `sec:invariants-calib`. -/
noncomputable def residual (logm : ι → ℝ) (n S : ι → ℚ) (i j : ι) : ℝ :=
  (logm i - logm j) -
    (((n i : ℝ) - n j) * Real.log phi + ((S i : ℝ) - S j) / 2 * Real.log Real.pi)

theorem residual_cross (M : SectorModel ι σ) (i j : ι) :
    residual M.logMass M.n M.S i j = M.C (M.sector i) - M.C (M.sector j) := by
  unfold residual logMass; ring

theorem residual_same_sector (M : SectorModel ι σ) {i j : ι} (h : M.sector i = M.sector j) :
    residual M.logMass M.n M.S i j = 0 := by
  rw [residual_cross, h, sub_self]

theorem residual_cocycle (l : ι → ℝ) (n S : ι → ℚ) (i j k : ι) :
    residual l n S i j + residual l n S j k + residual l n S k i = 0 := by
  unfold residual; ring

/-- `cor:gauge-inv`: a reference shift with recalibrated `m₀` leaves every mass unchanged. -/
theorem shiftRef_logMass (M : SectorModel ι σ) (nr Sr : ℚ) :
    (M.shiftRef nr Sr).logMass = M.logMass := by
  funext i; simp only [logMass, shiftRef]; push_cast; ring

/-- `lem:scheme`: a scheme change `log mᵢ ↦ log mᵢ + δ + δ_σ` is absorbed into `m₀, C_σ`. -/
theorem scheme_change (M : SectorModel ι σ) (δ : ℝ) (δσ : σ → ℝ) :
    ∃ M' : SectorModel ι σ, M'.n = M.n ∧ M'.S = M.S ∧ M'.sector = M.sector ∧
      ∀ i, M'.logMass i = M.logMass i + δ + δσ (M.sector i) :=
  ⟨{ M with logm0 := M.logm0 + δ, C := fun s => M.C s + δσ s }, rfl, rfl, rfl,
    fun i => by simp only [logMass]; ring⟩

/-- Calibration of `m₀` by a reference `r₀` in the base sector `σ₀` with `C_{σ₀} = 0`. -/
theorem calib_unique (M : SectorModel ι σ) (σ0 : σ) (r0 : ι) (hr0 : M.sector r0 = σ0)
    (hC : M.C σ0 = 0) :
    M.logm0 = M.logMass r0 - M.n r0 * Real.log phi - M.S r0 / 2 * Real.log Real.pi := by
  simp only [logMass, hr0, hC]; ring

/-- Sector constant computed from a reference `r` (`subsec:calib-refs`). -/
noncomputable def calibC (logm : ι → ℝ) (n S : ι → ℚ) (logm0 : ℝ) (r : ι) : ℝ :=
  logm r - logm0 - (n r : ℝ) * Real.log phi - (S r : ℝ) / 2 * Real.log Real.pi

theorem calib_C (M : SectorModel ι σ) (r : ι) :
    M.C (M.sector r) = calibC M.logMass M.n M.S M.logm0 r := by
  simp only [calibC, logMass]; ring

/-- Two references give the same sector constant iff their residual vanishes. -/
theorem calibC_eq_iff (l : ι → ℝ) (n S : ι → ℚ) (l0 : ℝ) (r r' : ι) :
    calibC l n S l0 r = calibC l n S l0 r' ↔ residual l n S r r' = 0 := by
  unfold calibC residual
  constructor <;> intro h <;> linarith

theorem log_phi_pos : 0 < Real.log phi := Real.log_pos one_lt_phi

/-- Counterexample to `core.tex` `th:gauge-equiv` (linear part): the basis change
`T = !![0,-1;1,0]` cannot be absorbed by recalibrating `m₀` and `C_σ`. -/
theorem sl2_not_absorbable :
    ∃ (T : SL2Z) (nS : Fin 2 → ℤ × ℤ) (l0 : ℝ) (C : Unit → ℝ),
      ¬ ∃ (l0' : ℝ) (C' : Unit → ℝ), ∀ i,
        (SectorModel.ofInt (fun i => sl2Act T (nS i)) l0' C').logMass i =
          (SectorModel.ofInt nS l0 C).logMass i := by
  refine ⟨⟨!![0, -1; 1, 0], by decide⟩, ![(0, 0), (1, 1)], 0, fun _ => 0, ?_⟩
  rintro ⟨l0', C', h⟩
  have h0 := h 0
  have h1 := h 1
  simp [logMass, ofInt, sl2Act] at h0 h1
  have := log_phi_pos
  linarith

/-- Counterexample to the invariance clauses of `core.tex` `prop:inv` (1) and
`subsec:calib-refs`: relabelling quantum numbers by `T = !![0,-1;1,0]` (masses fixed) turns an
in-sector residual `R₀₁ = 0` into `R₀₁ = -2 log φ ≠ 0`. -/
theorem residual_not_sl2_invariant :
    ∃ (T : SL2Z) (nS : Fin 2 → ℤ × ℤ),
      residual (SectorModel.ofInt nS 0 (fun _ => 0)).logMass (fun i => ((nS i).1 : ℚ))
          (fun i => ((nS i).2 : ℚ)) 0 1 = 0 ∧
        residual (SectorModel.ofInt nS 0 (fun _ => 0)).logMass
          (fun i => ((sl2Act T (nS i)).1 : ℚ)) (fun i => ((sl2Act T (nS i)).2 : ℚ)) 0 1 ≠ 0 := by
  refine ⟨⟨!![0, -1; 1, 0], by decide⟩, ![(0, 0), (1, 1)], ?_, ?_⟩
  · exact residual_same_sector (SectorModel.ofInt _ 0 _) rfl
  · have := log_phi_pos
    simp [residual, logMass, ofInt, sl2Act]
    intro h
    linarith

end FHQM
