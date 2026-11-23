import FHQM.Gauge
open FHQM

variable {ι σ : Type*} (M : SectorModel ι σ)

example (i j : ι) (h : M.sector i = M.sector j) : residual M.logMass M.n M.S i j = 0 :=
  residual_same_sector M h
example (i j : ι) :
    residual M.logMass M.n M.S i j = M.C (M.sector i) - M.C (M.sector j) :=
  residual_cross M i j
example (l : ι → ℝ) (n S : ι → ℚ) (i j k : ι) :
    residual l n S i j + residual l n S j k + residual l n S k i = 0 := residual_cocycle l n S i j k
-- fermion-sized reference shift keeps all masses
example (i : ι) : (M.shiftRef (1/2) (1/2)).logMass i = M.logMass i := by
  rw [shiftRef_logMass]
example (δ : ℝ) (δσ : σ → ℝ) : ∃ M' : SectorModel ι σ, M'.n = M.n ∧ M'.S = M.S ∧
    M'.sector = M.sector ∧ ∀ i, M'.logMass i = M.logMass i + δ + δσ (M.sector i) :=
  scheme_change M δ δσ
example (σ0 : σ) (r0 : ι) (hr0 : M.sector r0 = σ0) (hC : M.C σ0 = 0) :
    M.logm0 = M.logMass r0 - M.n r0 * Real.log phi - M.S r0 / 2 * Real.log Real.pi :=
  calib_unique M σ0 r0 hr0 hC
example (r : ι) : M.C (M.sector r) = calibC M.logMass M.n M.S M.logm0 r := calib_C M r
example (l : ι → ℝ) (n S : ι → ℚ) (l0 : ℝ) (r r' : ι) :
    calibC l n S l0 r = calibC l n S l0 r' ↔ residual l n S r r' = 0 := calibC_eq_iff l n S l0 r r'
example : ∃ (T : SL2Z) (nS : Fin 2 → ℤ × ℤ) (l0 : ℝ) (C : Unit → ℝ),
    ¬ ∃ (l0' : ℝ) (C' : Unit → ℝ), ∀ i,
      (SectorModel.ofInt (fun i => sl2Act T (nS i)) l0' C').logMass i =
        (SectorModel.ofInt nS l0 C).logMass i := sl2_not_absorbable

/-- info: 'FHQM.sl2_not_absorbable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sl2_not_absorbable
/-- info: 'FHQM.residual_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms residual_cross

-- prop:inv (1) invariance under T ∈ SL(2,ℤ) is false
example : ∃ (T : SL2Z) (nS : Fin 2 → ℤ × ℤ),
    residual (SectorModel.ofInt nS 0 (fun _ => 0)).logMass (fun i => ((nS i).1 : ℚ))
        (fun i => ((nS i).2 : ℚ)) 0 1 = 0 ∧
      residual (SectorModel.ofInt nS 0 (fun _ => 0)).logMass
        (fun i => ((sl2Act T (nS i)).1 : ℚ)) (fun i => ((sl2Act T (nS i)).2 : ℚ)) 0 1 ≠ 0 :=
  residual_not_sl2_invariant
