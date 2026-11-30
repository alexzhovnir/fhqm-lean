import FHQM.KoideMerkaba
open FHQM

/-! The root-mass matrix as a spin-1 Hamiltonian about the axis of the star tetrahedron. -/

example (δ : ℝ) :
    1 + √2 * Real.cos δ = (1 - √2 / 2 * Real.cos δ) + 3 * √2 / 2 * Real.cos δ :=
  merkaba_level_axis δ

example (δ : ℝ) :
    1 + √2 * Real.cos (δ - (Real.pi - Real.pi / 3)) =
      (1 - √2 / 2 * Real.cos δ) + √3 * √2 / 2 * Real.sin δ := merkaba_level_plus δ

example (δ : ℝ) :
    1 + √2 * Real.cos (δ + (Real.pi - Real.pi / 3)) =
      (1 - √2 / 2 * Real.cos δ) - √3 * √2 / 2 * Real.sin δ := merkaba_level_minus δ

example (δ : ℝ) :
    (3 * √2 / 2 * Real.cos δ) ^ 2 / (9 / 2) + (√3 * √2 / 2 * Real.sin δ) ^ 2 / (3 / 2) = 1 :=
  merkaba_ellipse δ

/-- info: 'FHQM.merkaba_level_minus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms merkaba_level_minus

/-- info: 'FHQM.merkaba_ellipse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms merkaba_ellipse
