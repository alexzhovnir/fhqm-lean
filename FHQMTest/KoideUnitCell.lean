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

example (ρ δ : ℝ) :
    conj (⟨ρ * Real.cos δ, ρ * Real.sin δ⟩ : ℂ) * conj (⟨ρ * Real.cos δ, ρ * Real.sin δ⟩ : ℂ) =
      (⟨ρ * Real.cos (3 * δ), -(ρ * Real.sin (3 * δ))⟩ : ℂ) * ⟨ρ * Real.cos δ, ρ * Real.sin δ⟩ :=
  weak_value_loop ρ δ

example : conj spinEta * conj spinEta = ((1 : ℂ) + I)⁻¹ * spinEta := cube_weak_value

example (k : ℝ) : Complex.normSq (((1 : ℂ) + I * k)⁻¹) = (((1 : ℂ) + I * k)⁻¹).re :=
  spreading_circle k

example (W : ℂ) (h1 : Complex.normSq W = W.re)
    (h2 : 1 - 3 * Complex.normSq W + 2 * Complex.normSq W * W.re = 0) :
    Complex.normSq W = 1 / 2 ∨ Complex.normSq W = 1 := spin_spread_unique W h1 h2

/-- info: 'FHQM.spin_spread_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spin_spread_unique

example : ((1 : ℂ) + I * (1 : ℝ))⁻¹ = conj (unbiasedB (Real.pi / 4)) := free_majorana

example : ((1 : ℂ) + I)⁻¹ * ((1 : ℂ) - I)⁻¹ = 1 / 2 := free_dirac

/-- info: 'FHQM.cube_weak_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cube_weak_value

example (b W : ℂ) (hb : b ≠ 0) (hW : conj b * conj b = W * b)
    (hdet : (circ 1 b (conj b)).det = 0) (hcircle : Complex.normSq W = W.re) :
    Complex.normSq b = 1 / 2 ∨ Complex.normSq b = 1 :=
  koide_from_spin_and_spread b W hb hW hdet hcircle

/-- info: 'FHQM.koide_from_spin_and_spread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms koide_from_spin_and_spread

example (c : ℝ) (h : c ≠ -1) : (1 + 3 * c) / (1 + c) ^ 2 = 1 ↔ c = 0 ∨ c = 1 := quadrature_iff c h

example (k k₀ : ℝ) : ((k + k₀) ^ 3 - k ^ 3) / 3 - k * k₀ ^ 2 = k₀ * k ^ 2 + k₀ ^ 3 / 3 :=
  leg_is_free_times_phase k k₀
