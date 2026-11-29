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

/-! After the independent review: the operations of a leg, the parameter count, the conventions. -/

example (ψ : ℝ → ℂ) : legEvolve 0 ψ = ψ := legEvolve_zero ψ

example (ψ : ℝ → ℂ) (ψ' : ℂ) (k t : ℝ) (hψ : HasDerivAt ψ ψ' (k + t)) :
    ∃ dt dk : ℂ, HasDerivAt (fun s : ℝ => legEvolve s ψ k) dt t ∧
      HasDerivAt (fun x : ℝ => legEvolve t ψ x) dk k ∧
      I * dt = (k : ℂ) ^ 2 * legEvolve t ψ k + I * dk :=
  legEvolve_schrodinger ψ ψ' k t hψ

example (ψ : ℝ → ℂ) (k k₀ : ℝ) :
    legShift (k₀ ^ 2) (legEvolve k₀ (legBoost k₀ ψ)) k =
      Complex.exp (-(I * (k₀ * (k : ℂ) ^ 2 + k₀ ^ 3 / 3))) * ψ k := leg_operator ψ k k₀

example (k₀ : ℝ) :
    ∫ k : ℝ, conj (legVacuum k) * legShift (k₀ ^ 2) (legEvolve k₀ (legBoost k₀ legVacuum)) k =
      Complex.exp (-(I * (k₀ ^ 3 / 3))) * ((Real.pi : ℂ) / (1 + I * k₀)) ^ (1 / 2 : ℂ) :=
  leg_overlap k₀

example (ψ : ℝ → ℂ) (k k₀ : ℝ) :
    legShift (k₀ ^ 2) (legEvolve k₀ (legBoost k₀
        (legShift (k₀ ^ 2) (legEvolve k₀ (legBoost k₀ ψ))))) k =
      Complex.exp (-(I * (2 * k₀ * (k : ℂ) ^ 2 + 2 * (k₀ ^ 3 / 3)))) * ψ k := leg_twice ψ k k₀

/-- info: 'FHQM.legEvolve_schrodinger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms legEvolve_schrodinger

/-- info: 'FHQM.leg_operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms leg_operator

/-- info: 'FHQM.leg_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms leg_overlap

example (s T : ℝ) (hs : 0 < s) :
    ∫ k : ℝ, Complex.exp (-((s : ℂ) ^ 2 * (k : ℂ) ^ 2)) *
        Complex.exp (-(I * (T * (k : ℂ) ^ 2 + T ^ 3 / 3))) =
      Complex.exp (-(I * (T ^ 3 / 3))) * ((Real.pi : ℂ) / ((s : ℂ) ^ 2 + I * T)) ^ (1 / 2 : ℂ) :=
  leg_amplitude_width s T hs

example (s T : ℝ) (hs : s ≠ 0) :
    (s : ℂ) ^ 2 / ((s : ℂ) ^ 2 + I * T) = ((1 : ℂ) + I * ((T / s ^ 2 : ℝ) : ℂ))⁻¹ :=
  leg_width_kappa s T hs

example (κ s : ℝ) : 2 / 3 * (κ * s ^ 2) ^ 3 = 2 / 3 * (s ^ 3) ^ 2 * κ ^ 3 := leg_two_parameters κ s

example (k k₀ c : ℝ) :
    ((k + k₀) ^ 3 - k ^ 3) / 3 + c * k₀ - k * k₀ ^ 2 = k₀ * k ^ 2 + k₀ ^ 3 / 3 + c * k₀ :=
  leg_energy_zero k k₀ c

example (k₀ : ℝ) : ∫ t in (0 : ℝ)..k₀, (k₀ - t) * (2 * (k₀ - t)) = 2 / 3 * (k₀ * k₀ ^ 2) :=
  leg_area k₀

/-- info: 'FHQM.leg_amplitude_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms leg_amplitude_width

/-- info: 'FHQM.leg_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms leg_area

example (W : ℂ) (hn : Complex.normSq W ≠ 0)
    (h2 : 1 - 3 * Complex.normSq W + 2 * Complex.normSq W * W.re = 0) :
    Complex.normSq W - W.re =
      (Complex.normSq W - 1) * (2 * Complex.normSq W - 1) / (2 * Complex.normSq W) :=
  circle_defect W hn h2

example : √2 / 2 * Real.cos (2 / 3 + Real.pi / 4) - 1 / 2 < 0 := neutrino_flux_outside

example : 1 + √2 * Real.cos (2 / 9 + Real.pi / 12 + 2 * Real.pi / 3) < 0 := neutrino_root_negative

/-- info: 'FHQM.circle_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms circle_defect

/-- info: 'FHQM.neutrino_flux_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms neutrino_flux_outside

/-- info: 'FHQM.neutrino_root_negative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms neutrino_root_negative

example (l m n : ℝ × ℝ × ℝ) (c : ℝ) (hc : c ≠ -1)
    (hl : l.1 ^ 2 + l.2.1 ^ 2 + l.2.2 ^ 2 = 1) (hm : m.1 ^ 2 + m.2.1 ^ 2 + m.2.2 ^ 2 = 1)
    (hn : n.1 ^ 2 + n.2.1 ^ 2 + n.2.2 ^ 2 = 1)
    (hln : l.1 * n.1 + l.2.1 * n.2.1 + l.2.2 * n.2.2 = c)
    (hnm : n.1 * m.1 + n.2.1 * m.2.1 + n.2.2 * m.2.2 = c)
    (hml : m.1 * l.1 + m.2.1 * l.2.1 + m.2.2 * l.2.2 = c) :
    (((spinProj l * spinProj n * spinProj m).trace / (spinProj l * spinProj m).trace)⁻¹).re =
      (1 + 3 * c) / (1 + c) ^ 2 :=
  spin_weak_quadrature l m n c hc hl hm hn hln hnm hml

example :
    (spinProj (1, 0, 0) * spinProj (0, 0, 1) * spinProj (0, 1, 0)).trace /
        (spinProj (1, 0, 0) * spinProj (0, 1, 0)).trace = ((1 : ℂ) + I)⁻¹ := cube_weak_trace

/-- info: 'FHQM.spin_weak_quadrature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spin_weak_quadrature

/-- info: 'FHQM.cube_weak_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cube_weak_trace

example (μ : ℝ) :
    Complex.exp ((μ : ℂ) * (omega - 1)) =
      ⟨Real.exp (-(3 * μ / 2)) * Real.cos (√3 / 2 * μ),
        Real.exp (-(3 * μ / 2)) * Real.sin (√3 / 2 * μ)⟩ := coherent_triangle μ

example (Φ : ℝ) : Real.exp (-(Φ / √3)) = √2 / 2 ↔ Φ = √3 / 2 * Real.log 2 :=
  coherent_triangle_koide Φ

example : √3 / 2 * Real.log 2 < 2 / 3 := coherent_triangle_misses

/-- info: 'FHQM.coherent_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms coherent_triangle

/-- info: 'FHQM.coherent_triangle_koide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms coherent_triangle_koide

/-- info: 'FHQM.coherent_triangle_misses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms coherent_triangle_misses
