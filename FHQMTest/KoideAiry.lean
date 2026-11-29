import FHQM.KoideAiry
open FHQM Complex Matrix ComplexConjugate

/-! The Airy cubic: the fibre, the stationary-phase data, three sectors, three-phase current. -/

example (θ : ℝ) : airyW (2 * Real.cos θ) = 2 / 3 * Real.cos (3 * θ) := airyW_cheb θ

example (δ : ℝ) :
    airyW (2 * Real.cos δ) = 2 / 3 * Real.cos (3 * δ) ∧
      airyW (2 * Real.cos (δ + 2 * Real.pi / 3)) = 2 / 3 * Real.cos (3 * δ) ∧
      airyW (2 * Real.cos (δ + 4 * Real.pi / 3)) = 2 / 3 * Real.cos (3 * δ) :=
  airyW_generations δ

/-- info: 'FHQM.airyW_generations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms airyW_generations

example (θ : ℝ) : 1 + √2 * Real.cos θ = 1 + 2 * Real.cos θ / √2 := brannen_airy θ

example (θ : ℝ) : |airyW (2 * Real.cos θ)| ≤ 2 / 3 := airyW_fibre_bound θ

example (t : ℝ) : airyW t - airyW 1 = (t - 1) ^ 2 * (t + 2) / 3 := airyW_sub_min t

example (t : ℝ) : airyW t - airyW (-1) = (t + 1) ^ 2 * (t - 2) / 3 := airyW_sub_max t

example (t : ℝ) : HasDerivAt airyW (t ^ 2 - 1) t := airyW_hasDerivAt t

example (t : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2 - 1) (2 * t) t := airyW_second t

example : |airyW 1| / 3 = 2 / 9 ∧ 2 / √(2 : ℝ) = √2 := airy_lepton_numbers

/-- info: 'FHQM.airy_lepton_numbers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms airy_lepton_numbers

example : saddleAmp 2 (2 / 3) = unbiasedB (2 / 3) := saddleAmp_airy

example (φ : ℝ) :
    unbiasedB φ * unbiasedB φ * unbiasedB φ =
      ⟨√2 / 4 * Real.cos (3 * φ), √2 / 4 * Real.sin (3 * φ)⟩ := unbiasedB_cube φ

example :
    unbiasedB (2 / 9) * unbiasedB (2 / 9) * unbiasedB (2 / 9) =
      ⟨1 / 2 * (saddleAmp 2 (2 / 3)).re, 1 / 2 * (saddleAmp 2 (2 / 3)).im⟩ := lepton_loop_saddle

/-- info: 'FHQM.lepton_loop_saddle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lepton_loop_saddle

example (y₀ y₁ : ℂ) : y₀ + omega * y₁ + omega ^ 2 * (-omega * y₀ - omega ^ 2 * y₁) = 0 :=
  airy_dependence y₀ y₁

example : airyR * airyR * airyR = 1 := airyR_cube

example : airyR *ᵥ ![1, 1] = ![1, 1] := airyR_eigen_one

example : airyR *ᵥ ![1, omega] = omega • ![1, omega] := airyR_eigen_omega

/-- info: 'FHQM.airyR_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms airyR_cube

example : stokesU * stokesL * stokesU = !![0, I; I, 0] := stokes_product

example : stokesU * stokesL * stokesU * !![0, -I; -I, 0] = 1 := stokes_monodromy

/-- info: 'FHQM.stokes_monodromy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stokes_monodromy

example (a θ : ℝ) :
    ((√2 * a * Real.cos θ) ^ 2 + (√2 * a * Real.cos (θ + 2 * Real.pi / 3)) ^ 2 +
      (√2 * a * Real.cos (θ + 4 * Real.pi / 3)) ^ 2) / 3 = a ^ 2 := three_phase_rms a θ

example (a θ : ℝ) :
    (a * (1 + √2 * Real.cos θ)) ^ 2 + (a * (1 + √2 * Real.cos (θ + 2 * Real.pi / 3))) ^ 2 +
      (a * (1 + √2 * Real.cos (θ + 4 * Real.pi / 3))) ^ 2 = 6 * a ^ 2 := three_phase_power a θ

example : 1 + √2 * Real.cos (3 * Real.pi / 4) = 0 := band_zero

example (δ : ℝ) :
    twistT δ * twistT δ * twistT δ =
      (⟨Real.cos (3 * δ), Real.sin (3 * δ)⟩ : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := twist_cube δ

/-- info: 'FHQM.twist_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms twist_cube

example (p : ℝ) : fieldPhase 1 p = airyW p := fieldPhase_one p

example (p₀ p : ℝ) :
    fieldPhase p₀ p - -(2 / 3 * p₀ ^ 3) = (p - p₀) ^ 2 * (p + 2 * p₀) / 3 := fieldPhase_sub p₀ p

example (p₀ : ℝ) : kennardPhase (1 / 2) 1 (2 * p₀) = 2 / 3 * p₀ ^ 3 := kennard_return p₀

example : kennardPhase (1 / 2) 1 2 = 2 / 3 := kennard_unit

example (p₀ : ℝ) : p₀ ^ 2 * (2 * p₀) = 3 * (2 / 3 * p₀ ^ 3) := bounce_energy_time p₀

example : saddleAmp (2 * 1) (2 / 3 * 1 ^ 3) = unbiasedB (3 * (2 / 9)) := field_lepton_numbers

/-- info: 'FHQM.field_lepton_numbers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms field_lepton_numbers

example (p₀ : ℝ) : propPhase 0 0 (2 * p₀) = -(2 / 3 * p₀ ^ 3) := propPhase_round p₀

example (p₀ : ℝ) (h : p₀ ≠ 0) : propPhase (p₀ ^ 2) 0 p₀ = -(p₀ ^ 3 / 3) := propPhase_oneway p₀ h

example (t : ℝ) (ht : 0 < t) : √(4 * Real.pi * t) / √(4 * Real.pi * (2 * t)) = 1 / √2 :=
  round_trip_modulus t ht

example : (1 + 2 * (1 / 2 : ℝ) ^ 1) / 3 = 2 / 3 ∧ (1 + 2 * (1 / 2 : ℝ) ^ 2) / 3 = 1 / 2 :=
  spread_koide

example (Λ : ℝ) (h : Λ ≠ 0) : 2 * Λ / 3 * (1 / (2 * Λ)) = 1 / 3 := field_family_invariant Λ h

example (Λ : ℝ) (h : Λ ≠ 0) : 1 / (2 * Λ) = 1 / 2 ↔ Λ = 1 := field_family_koide Λ h

example (Λ : ℝ) (h : 0 < Λ) : (1 + 2 * (1 / (2 * Λ))) / 3 = 2 * Λ / 3 ↔ Λ = 1 :=
  field_family_flux_eq_Q Λ h

/-- info: 'FHQM.field_family_flux_eq_Q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms field_family_flux_eq_Q

/-- info: 'FHQM.round_trip_modulus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms round_trip_modulus
