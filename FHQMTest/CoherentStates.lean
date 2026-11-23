import FHQM.CoherentStates
open FHQM MeasureTheory

example (z : ℂ) (n : ℕ) :
    (Real.sqrt ((n : ℝ) + 1) : ℂ) * coh z (n + 1) = z * coh z n := coh_annihilation z n
example (z : ℂ) : HasSum (fun n => ‖coh z n‖ ^ 2) 1 := coh_normalized z
-- uniqueness: hypotheses are only the eigen-equation and normalization
example (c : ℕ → ℂ) (z : ℂ)
    (heig : ∀ n : ℕ, (Real.sqrt ((n : ℝ) + 1) : ℂ) * c (n + 1) = z * c n)
    (hnorm : HasSum (fun n => ‖c n‖ ^ 2) 1) : ‖c 0‖ ^ 2 = Real.exp (-‖z‖ ^ 2) :=
  vacuum_overlap_of_eigen heig hnorm
example (z : ℂ) : ‖coh z 0‖ ^ 2 = Real.exp (-‖z‖ ^ 2) := coh_vacuum z
-- Lebesgue measure on ℂ, stated explicitly
example : ∫ z : ℂ, ‖coh z 0‖ ^ 2 ∂(volume : Measure ℂ) = Real.pi := vacuum_phase_volume
example : ∫ z : ℂ, ‖coh z 0‖ ^ 2 = gaussVol 1 2 := vacuum_phase_volume_eq_gaussVol
-- the vacuum itself: z = 0
example : ‖coh 0 0‖ ^ 2 = 1 := by rw [coh_vacuum]; simp

/--
info: 'FHQM.vacuum_overlap_of_eigen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms vacuum_overlap_of_eigen
/-- info: 'FHQM.vacuum_phase_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms vacuum_phase_volume

-- canonical commutation relation of the Fock ladder operators
example (c : ℕ → ℂ) (n : ℕ) : ann (cre c) n - cre (ann c) n = c n := ccr c n
-- rescaled operators (λ a): the Gaussian weight is 1/|λ|², i.e. α ↔ CCR normalization
example (c : ℕ → ℂ) (lam w : ℂ) (hlam : lam ≠ 0)
    (heig : ∀ n, lam * ann c n = w * c n) (hnorm : HasSum (fun n => ‖c n‖ ^ 2) 1) :
    ‖c 0‖ ^ 2 = Real.exp (-(‖w‖ ^ 2 / ‖lam‖ ^ 2)) :=
  vacuum_overlap_of_eigen_scaled hlam heig hnorm
/-- info: 'FHQM.ccr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ccr
