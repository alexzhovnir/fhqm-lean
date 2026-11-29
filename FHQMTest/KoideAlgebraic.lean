import FHQM.KoideAlgebraic
open FHQM Real

/-! No algebraic mechanism gives the angle `2/9` exactly. -/

example (θ : ℝ) :
    (1 + √2 * Real.cos θ) ^ 3 - 3 * (1 + √2 * Real.cos θ) ^ 2 + 3 / 2 * (1 + √2 * Real.cos θ) =
      √2 / 2 * Real.cos (3 * θ) - 1 / 2 := lepton_cubic θ

example (θ : ℝ) :
    Real.cos (3 * (θ + 2 * π / 3)) = Real.cos (3 * θ) ∧
      Real.cos (3 * (θ + 4 * π / 3)) = Real.cos (3 * θ) := lepton_cubic_generations θ

example : IsAlgebraic ℚ (√2 : ℝ) := isAlgebraic_sqrt_two

example (hLW : Transcendental ℚ (Real.cos (2 / 3))) :
    Transcendental ℚ ((1 + √2 * Real.cos (2 / 9)) * (1 + √2 * Real.cos (2 / 9 + 2 * π / 3)) *
      (1 + √2 * Real.cos (2 / 9 + 4 * π / 3))) := lepton_product_transcendental hLW

example (hLW : Transcendental ℚ (Real.cos (2 / 3))) :
    Transcendental ℚ (1 + √2 * Real.cos (2 / 9)) ∨
      Transcendental ℚ (1 + √2 * Real.cos (2 / 9 + 2 * π / 3)) ∨
        Transcendental ℚ (1 + √2 * Real.cos (2 / 9 + 4 * π / 3)) := lepton_root_transcendental hLW

example :
    ((3 + √3) / 2 : ℝ) ^ 2 - 3 * ((3 + √3) / 2) + 3 / 2 = 0 ∧
      ((3 - √3) / 2 : ℝ) ^ 2 - 3 * ((3 - √3) / 2) + 3 / 2 = 0 := massless_cubic_roots

/-- info: 'FHQM.lepton_product_transcendental' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lepton_product_transcendental

/-- info: 'FHQM.lepton_root_transcendental' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lepton_root_transcendental

/-- info: 'FHQM.lepton_cubic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lepton_cubic
