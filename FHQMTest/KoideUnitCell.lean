import FHQM.KoideUnitCell
open FHQM Complex ComplexConjugate MeasureTheory

/-! One exact amplitude: the unit cell of a particle in a uniform field. -/

example (T : ℝ) :
    ∫ k : ℝ, Complex.exp (-(k : ℂ) ^ 2) * Complex.exp (-(I * (T * (k : ℂ) ^ 2 + T ^ 3 / 3))) =
      Complex.exp (-(I * (T ^ 3 / 3))) * ((Real.pi : ℂ) / (1 + I * T)) ^ (1 / 2 : ℂ) :=
  leg_amplitude T

/-- info: 'FHQM.leg_amplitude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms leg_amplitude

example (k₀ : ℝ) : Complex.normSq (((1 : ℂ) + I * k₀)⁻¹) = 1 / (1 + k₀ ^ 2) := leg_sq_modulus k₀

example (k₀ : ℝ) : (1 : ℝ) / (1 + k₀ ^ 2) = 1 / 2 ↔ k₀ ^ 2 = 1 := leg_koide_iff k₀

example (k₀ : ℝ) (hk : 0 < k₀) (h : (1 : ℝ) / (1 + k₀ ^ 2) = 1 / 2) : 2 / 3 * k₀ ^ 3 = 2 / 3 :=
  leg_phase_of_koide k₀ hk h

example :
    (⟨Real.cos (2 / 3), -Real.sin (2 / 3)⟩ : ℂ) * ((1 : ℂ) + I * (1 : ℝ))⁻¹ =
      conj (unbiasedB (2 / 3 + Real.pi / 4)) := leg_sq_unit

example :
    (⟨Real.cos (2 / 3), -Real.sin (2 / 3)⟩ : ℂ) * ((√2 / 2 : ℝ) : ℂ) = conj (unbiasedB (2 / 3)) :=
  leg_sq_unit_charged

/-- info: 'FHQM.leg_sq_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms leg_sq_unit

/-- info: 'FHQM.leg_phase_of_koide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms leg_phase_of_koide
