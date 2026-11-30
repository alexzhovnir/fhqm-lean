import FHQM.KoideEdges
open FHQM

/-! Three rotating edges of a tetrahedron: Koide's number holds on average. -/

example (c : ℝ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), (c + (1 - c) * Real.cos x) ^ 2 =
      2 * Real.pi * (c ^ 2 + (1 - c) ^ 2 / 2) := cone_square_integral c

example (c : ℝ) : c ^ 2 + (1 - c) ^ 2 / 2 = 1 / 2 ↔ c = 0 ∨ c = 2 / 3 := cone_average_iff c

example (c : ℝ) : (1 + 2 * (c ^ 2 + (1 - c) ^ 2 / 2)) / 3 = 2 / 3 ↔ c = 0 ∨ c = 2 / 3 :=
  cone_koide_average_iff c

/-- info: 'FHQM.cone_square_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cone_square_integral

/-- info: 'FHQM.cone_average_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cone_average_iff

/-- info: 'FHQM.cone_koide_average_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cone_koide_average_iff

example : Real.sinh (Real.log (1 + √2)) = 1 := koide_circle_unit

example (θ : ℝ) : Real.sinh (Real.log (1 + √2)) * θ = θ := koide_circle_arc θ

/-- info: 'FHQM.koide_circle_arc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms koide_circle_arc
