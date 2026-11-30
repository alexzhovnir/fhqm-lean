import FHQM.KoideMassPlane
open FHQM Real

/-! Why a constant force: energy is linear in mass. -/

example (m k : ℝ) : HasDerivAt (fun μ : ℝ => μ + k ^ 2) 1 m := rest_energy_force m k

example (t : ℝ) : (1 - (1 - t) ^ 2) + (1 - t) ^ 2 = 1 := mass_ramp t

example : ∫ t in (0 : ℝ)..1, (1 - (1 - t) ^ 2) = 2 / 3 := mass_ramp_phase

example (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : √(1 - (1 - t) ^ 2) ^ 2 + (1 - t) ^ 2 = 1 :=
  amplitude_circle t ht

example (a : ℝ) : ∫ x in (0 : ℝ)..a, 2 * x = a ^ 2 := intensity_weight a

example : ∫ s in (0 : ℝ)..(π / 2), Real.cos s ^ 2 = π / 4 := wallis_two

example : ∫ s in (0 : ℝ)..(π / 2), Real.cos s ^ 3 = 2 / 3 := wallis_three

/-- info: 'FHQM.mass_ramp_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mass_ramp_phase

/-- info: 'FHQM.wallis_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wallis_three

/-- info: 'FHQM.amplitude_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms amplitude_circle
