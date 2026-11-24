import FHQM.FlavourCP
open FHQM

example (a s13 : ℝ) : cosDeltaB1 a s13 (1 / 2) = 0 := cosDeltaB1_zero a s13
example (s13 : ℝ) : cosDeltaTM1 s13 (1 / 2) = 0 := cosDeltaTM1_zero s13
-- TM2 (a = 1/3): upper octant ⇔ cos δ < 0, for the measured range of θ13
example {s13 s23 : ℝ} (h13 : 0 < s13) (h13' : s13 < 1 / 4) (h23 : 0 < s23) (h23' : s23 < 1) :
    cosDeltaB1 (1 / 3) s13 s23 < 0 ↔ 1 / 2 < s23 :=
  cosDeltaB1_neg_iff (by norm_num) h13 h23 h23' (by linarith) (by linarith)
-- TM1: upper octant ⇔ cos δ > 0
example {s13 s23 : ℝ} (h13 : 0 < s13) (h13' : s13 < 1 / 5) (h23 : 0 < s23) (h23' : s23 < 1) :
    0 < cosDeltaTM1 s13 s23 ↔ 1 / 2 < s23 := cosDeltaTM1_pos_iff h13 h13' h23 h23'

/-- info: 'FHQM.cosDeltaTM1_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cosDeltaTM1_pos_iff
/-- info: 'FHQM.cosDeltaB1_neg_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cosDeltaB1_neg_iff
