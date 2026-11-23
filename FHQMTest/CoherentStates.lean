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

-- In the textbook real quadratures w = q + i p (w = √2 z) the weight is 1/2, not 1 …
example (c : ℕ → ℂ) (w : ℂ) (heig : ∀ n, (Real.sqrt 2 : ℂ) * ann c n = w * c n)
    (hnorm : HasSum (fun n => ‖c n‖ ^ 2) 1) : ‖c 0‖ ^ 2 = Real.exp (-‖w‖ ^ 2 / 2) :=
  vacuum_overlap_real_quadratures heig hnorm
-- … and the same phase-space cell has volume 2π, not π.
example : gaussVol (1 / 2) 2 = 2 * Real.pi := gaussVol_half_two
-- The commutation relation alone does not fix the normalization: (μ a, μ⁻¹ a†) satisfies it too.
example (μ : ℂ) (hμ : μ ≠ 0) (c : ℕ → ℂ) (n : ℕ) :
    μ * ann (fun k => μ⁻¹ * cre c k) n - μ⁻¹ * cre (fun k => μ * ann c k) n = c n :=
  ccr_rescaled hμ c n
/--
info: 'FHQM.vacuum_overlap_of_eigen_scaled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms vacuum_overlap_of_eigen_scaled
