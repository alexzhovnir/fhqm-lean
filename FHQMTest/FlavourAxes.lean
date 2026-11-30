import FHQM.FlavourAxes
open FHQM

example : icoR (0, 1, phi) = (0, 1, phi) := icoR_axis
example : icoR (1, phi, 0) = (-1, phi, 0) := icoR_vertex
example (x y z : ℝ) :
    (icoR (x, y, z)).1 ^ 2 + (icoR (x, y, z)).2.1 ^ 2 + (icoR (x, y, z)).2.2 ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 :=
  icoR_isometry x y z
example {s12 s13 : ℝ} (h13 : s13 ≠ 1) (h : s12 * (1 - s13) = 1 / 3) : s12 = 1 / 3 / (1 - s13) :=
  sumrule_B1 h13 h
example {s12 s13 : ℝ} (h13 : s13 ≠ 1) (h : (1 - s12) * (1 - s13) = 2 / 3) :
    s12 = 1 - 2 / 3 / (1 - s13) := sumrule_B2 h13 h
example : 0.282 < 1 / (2 + phi) / (1 - 0.022) ∧ 1 / (2 + phi) / (1 - 0.022) < 0.283 := golden_value

/-- info: 'FHQM.icoR_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms icoR_isometry
/-- info: 'FHQM.golden_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms golden_value
