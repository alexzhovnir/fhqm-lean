import FHQM.KoideStarTetrahedron
open FHQM

/-! The root-mass matrix as a spin-1 Hamiltonian about the axis of the star tetrahedron. -/

example (δ : ℝ) :
    1 + √2 * Real.cos δ = (1 - √2 / 2 * Real.cos δ) + 3 * √2 / 2 * Real.cos δ :=
  startet_level_axis δ

example (δ : ℝ) :
    1 + √2 * Real.cos (δ - (Real.pi - Real.pi / 3)) =
      (1 - √2 / 2 * Real.cos δ) + √3 * √2 / 2 * Real.sin δ := startet_level_plus δ

example (δ : ℝ) :
    1 + √2 * Real.cos (δ + (Real.pi - Real.pi / 3)) =
      (1 - √2 / 2 * Real.cos δ) - √3 * √2 / 2 * Real.sin δ := startet_level_minus δ

example (δ : ℝ) :
    (3 * √2 / 2 * Real.cos δ) ^ 2 / (9 / 2) + (√3 * √2 / 2 * Real.sin δ) ^ 2 / (3 / 2) = 1 :=
  startet_ellipse δ

/-- info: 'FHQM.startet_level_minus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms startet_level_minus

/-- info: 'FHQM.startet_ellipse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms startet_ellipse

example (x : ℝ) : Real.cosh x - 1 = Real.exp (-x) ↔ Real.sinh x = 1 := thomas_doppler_iff x

example :
    (√2 - 1) / 2 - (√2 - 1) / 2 = (0 : ℝ) ∧ (√2 - 1) / 2 + (√2 - 1) / 2 = √2 - 1 ∧
      (√2 - 1) / 2 + (√2 + 1 - (√2 - 1) / 2) = √2 + 1 := neutrino_spin_one

/-- info: 'FHQM.thomas_doppler_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms thomas_doppler_iff

example (δ : ℝ) :
    1 + √2 * Real.cos (-δ - (Real.pi - Real.pi / 3)) =
      1 + √2 * Real.cos (δ + (Real.pi - Real.pi / 3)) := startet_duality δ

example : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 ∧ Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := startet_balance

/-- info: 'FHQM.startet_duality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms startet_duality

example : ((1 : ℝ) + 1 / 3) / (1 - 1 / 3) = 2 ∧ ((1 : ℝ) + 1 / 2) / (1 - 1 / 2) = 3 :=
  doppler_third_half

example (N : ℝ) (hN : N ≠ 0) :
    (1 / 3 : ℝ) * (2 / 3) = 2 / 9 ∧ ((1 : ℝ) / 3 + 2 / 3) / (1 + 1 / 3 * (2 / 3)) = 9 / 11 ∧
      1 / N * ((N - 1) / N) = (N - 1) / N ^ 2 := velocity_addition_thirds N hN
