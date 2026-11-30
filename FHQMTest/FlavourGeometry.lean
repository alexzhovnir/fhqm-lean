import FHQM.FlavourGeometry
open FHQM

example : 1 / (1 + phi ^ 2) = 1 / (2 + phi) ∧ 1 / (2 + phi) = (5 - Real.sqrt 5) / 10 := gra_sin_sq
example : Real.cos (Real.pi / 5) = phi / 2 := grb_cos
example : Real.sin (Real.pi / 5) ^ 2 = (3 - phi) / 4 := grb_sin_sq
example : Real.sin (Real.pi / 6) ^ 2 = 1 / 4 := hg_sin_sq
example : (0 : ℝ) * 1 + 1 * phi = phi * 1 ∧ (1 : ℝ) * 1 + 1 * phi = phi * phi := fib_eigen

/-- info: 'FHQM.gra_sin_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gra_sin_sq
/-- info: 'FHQM.grb_sin_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms grb_sin_sq
