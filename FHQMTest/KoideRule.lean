import FHQM.KoideRule
open FHQM

/-! A rule that repeats: no Koide line in the modular group; the commutator of the two steps; the
parameter of period three. -/

example (A B C : ℤ) (h : 3 * (B ^ 2 - 4 * A * C) = (2 * A + B + 2 * C) ^ 2) :
    A = 0 ∧ B = 0 ∧ C = 0 := modular_axis_not_koide A B C h

example (N s z : ℝ) (hN : N ≠ 0) : (N * (z - s) + s) / N = z - s * (1 - 1 / N) :=
  step_commutator N s z hN

example (u : ℝ) :
    -29 / 16 + 3 * √3 / 8 * u - 27 / 16 * u ^ 2 = -7 / 4 - 27 / 16 * (u - √3 / 9) ^ 2 :=
  period_three_parameter u

example (u : ℝ) : -29 / 16 + 3 * √3 / 8 * u - 27 / 16 * u ^ 2 ≤ -7 / 4 := period_three_le u

/-- info: 'FHQM.modular_axis_not_koide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms modular_axis_not_koide

/-- info: 'FHQM.period_three_parameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms period_three_parameter
