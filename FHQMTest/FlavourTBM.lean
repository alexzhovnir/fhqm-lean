import FHQM.FlavourTBM
open FHQM

/-! Full columns of the mixing matrix from the three perpendicular two-fold axes of the cube. -/

example (n : ℝ × ℝ × ℝ) (hn : n.1 ^ 2 + n.2.1 ^ 2 + n.2.2 ^ 2 ≠ 0) :
    chargeWeight omega n = chargeWeight (omega ^ 2) n := chargeWeight_mu_tau n hn

example (n : ℝ × ℝ × ℝ) (hn : n.1 ^ 2 + n.2.1 ^ 2 + n.2.2 ^ 2 ≠ 0) :
    chargeWeight 1 n + chargeWeight omega n + chargeWeight (omega ^ 2) n = 1 :=
  chargeWeight_total n hn

example : chargeWeight 1 (0, 1, 1) = 2 / 3 ∧ chargeWeight omega (0, 1, 1) = 1 / 6 ∧
    chargeWeight (omega ^ 2) (0, 1, 1) = 1 / 6 := tbm_column_one

example : chargeWeight 1 (1, 0, 0) = 1 / 3 ∧ chargeWeight omega (1, 0, 0) = 1 / 3 ∧
    chargeWeight (omega ^ 2) (1, 0, 0) = 1 / 3 := tbm_column_two

example : chargeWeight 1 (0, 1, -1) = 0 ∧ chargeWeight omega (0, 1, -1) = 1 / 2 ∧
    chargeWeight (omega ^ 2) (0, 1, -1) = 1 / 2 := tbm_column_three

/-- info: 'FHQM.tbm_column_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tbm_column_one

/-- info: 'FHQM.chargeWeight_mu_tau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chargeWeight_mu_tau
