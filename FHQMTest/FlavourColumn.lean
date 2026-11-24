import FHQM.FlavourColumn
open FHQM

example {v : ℝ × ℝ × ℝ} (h : icoR v = v) : v = (0, v.2.1, v.2.1 * phi) := icoR_fixed h
example (M : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (hc : ∀ v, icoR (M v) = M (icoR v)) :
    M (0, 1, phi) = (0, (M (0, 1, phi)).2.1, (M (0, 1, phi)).2.1 * phi) := ico_charged_axis M hc
example (M : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (hc : ∀ v, icoSy (M v) = M (icoSy v)) :
    M (0, 1, 0) = (0, (M (0, 1, 0)).2.1, 0) := ico_neutrino_axis M hc
example (M : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (hc : ∀ v, cubeT (M v) = M (cubeT v)) :
    M (1, 1, 1) = ((M (1, 1, 1)).1, (M (1, 1, 1)).1, (M (1, 1, 1)).1) := cube_charged_axis M hc

/-- info: 'FHQM.icoR_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms icoR_fixed
/-- info: 'FHQM.ico_charged_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ico_charged_axis
