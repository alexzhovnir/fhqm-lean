import FHQM.KoideConic
open FHQM Real

/-! Brannen's formula as the equation of a conic. -/

example (θ e : ℝ) :
    ((1 + e * Real.cos θ) ^ 2 + (1 + e * Real.cos (θ + 2 * π / 3)) ^ 2 +
        (1 + e * Real.cos (θ + 4 * π / 3)) ^ 2) /
      ((1 + e * Real.cos θ) + (1 + e * Real.cos (θ + 2 * π / 3)) +
        (1 + e * Real.cos (θ + 4 * π / 3))) ^ 2 = (1 + e ^ 2 / 2) / 3 := conic_ratio θ e

example (e : ℝ) : (1 + e ^ 2 / 2) / 3 = 2 / 3 ↔ e ^ 2 = 2 := conic_koide_iff e

example (ε : ℝ) : (1 + (1 + ε) / 2) / 3 = 1 / 2 + ε / 6 := conic_energy ε

example : 2 * Real.arcsin (1 / √2) = π / 2 := rutherford_right_angle

example (x : ℝ) : Real.cos x + Real.cos (x + 2 * π / 3) = Real.cos (x + π / 3) :=
  parabola_kissing x

example (α : ℝ) (hα : -1 < α) : ∫ x in (0 : ℝ)..1, x ^ α = 1 / (1 + α) := stop_exponent α hα

/-- info: 'FHQM.conic_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms conic_ratio

/-- info: 'FHQM.rutherford_right_angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rutherford_right_angle

/-- info: 'FHQM.stop_exponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stop_exponent
