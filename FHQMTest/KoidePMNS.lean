import FHQM.KoidePMNS
open FHQM Real

/-! Neutrino mixing from the structure of the masses: the exact parts. -/

example (ω b c : ℂ) (h : ω ^ 3 = 1) : c * 1 + 1 * ω + b * ω ^ 2 = (1 + b * ω + c * ω ^ 2) * ω :=
  circulant_fourier_row₂ ω b c h

example (ω b c : ℂ) (h : ω ^ 3 = 1) :
    b * 1 + c * ω + 1 * ω ^ 2 = (1 + b * ω + c * ω ^ 2) * ω ^ 2 := circulant_fourier_row₃ ω b c h

example :
    (0 : ℝ) * 1 + 1 * (1 + √2) = (1 + √2) * 1 ∧ (1 : ℝ) * 1 + 2 * (1 + √2) = (1 + √2) * (1 + √2) :=
  silver_vector

example : Real.tan (3 * π / 8) = 1 + √2 := silver_angle

/-- info: 'FHQM.silver_angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms silver_angle

/-- info: 'FHQM.circulant_fourier_row₃' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms circulant_fourier_row₃
