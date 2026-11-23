import FHQM.Basic
open FHQM
example : phi ^ 2 = phi + 1 := phi_sq
example : 1 < phi := one_lt_phi
example : 0 < phi := phi_pos
/-- info: 'FHQM.phi_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms phi_sq
