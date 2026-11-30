import FHQM.KoideIdealTriangle
open FHQM

/-! The ideal triangle of Lobachevsky's plane, its inscribed circle and horocycles. -/

example : Real.tanh (Real.log 3 / 2) = 1 / 2 := incircle_radius

example (h : ℝ) : ∫ _ in (-1 : ℝ)..1, (1 / h) = 2 / h := horocycle_arc h

example :
    (∫ _ in (-1 : ℝ)..1, (1 / (1 : ℝ))) = 2 ∧ (∫ _ in (-1 : ℝ)..1, (1 / (3 : ℝ))) = 2 / 3 ∧
      (∫ _ in (-1 : ℝ)..1, (1 / (9 : ℝ))) = 2 / 9 := horocycle_arcs

example (c : ℝ) (hc : 0 ≤ c) : 2 * c / (1 + c) = 2 / 3 ↔ c = 1 / 2 := ideal_polygon_arc_iff c hc

example (c : ℝ) (hc : c < 1) : (1 + c) / (1 - c) = 3 ↔ c = 1 / 2 := ideal_polygon_step_iff c hc

example :
    (2 : ℝ) - 1 * Real.cos (2 * Real.pi / 3) = 5 / 2 ∧ (5 / 2 : ℝ) / (1 + 5 / 2) = 5 / 7 :=
  wigner_triangle_angle

/-- info: 'FHQM.incircle_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms incircle_radius

/-- info: 'FHQM.horocycle_arcs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms horocycle_arcs

/-- info: 'FHQM.incircle_tangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms incircle_tangent

example : ∫ _ in (0 : ℝ)..1, (1 / √2) = 1 / √2 := schweikart_arc

example (x : ℝ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), 2 * x * (1 - x) * Real.sin (t / 2) = 8 * (x * (1 - x)) :=
  hypocycloid_arc x

example (N : ℝ) (hN : N ≠ 0) : 8 * (1 / N * (1 - 1 / N)) / 8 = (N - 1) / N ^ 2 :=
  hypocycloid_generations N hN

/-- info: 'FHQM.hypocycloid_arc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hypocycloid_arc

example (a φ : ℝ) :
    -(1 : ℝ) * 1 + Real.cos a * (√2 * Real.cos φ) + Real.sin a * (√2 * Real.sin φ) =
      -1 + √2 * Real.cos (a - φ) := lepton_line a φ

example : Real.cos (Real.pi / 4) / Real.sin (Real.pi / 6) = √2 := hexagon_inradius

example (N : ℝ) (hN : 1 < N) : (1 / √(N - 1)) ^ 2 = 1 / (N - 1) := cube_parallelism N hN

/-- info: 'FHQM.lepton_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lepton_line

/-- info: 'FHQM.hexagon_half_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hexagon_half_side

example (ε : ℝ) : -1 + √2 * Real.cos (Real.pi / 4 + ε) = Real.cos ε - Real.sin ε - 1 := electron_gap ε

/-- info: 'FHQM.neutrino_square_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms neutrino_square_side

example (φ : ℝ) : -(1 : ℝ) ^ 2 + (√2 * Real.cos φ) ^ 2 + (√2 * Real.sin φ) ^ 2 = 1 :=
  lepton_line_unit φ

example (a : ℝ) : -(1 : ℝ) ^ 2 + Real.cos a ^ 2 + Real.sin a ^ 2 = 0 := ideal_point_null a

example : -1 + √2 * Real.cos (Real.pi / 4) = 0 := lepton_line_massless

example :
    -1 + √2 * Real.cos 0 = √2 - 1 ∧ -1 + √2 * Real.cos (Real.pi / 4) = 0 ∧
      -1 + √2 * Real.cos Real.pi = -(√2 + 1) := neutrino_square_side

example (x : ℝ) :
    (Real.cos x - Real.cos (Real.pi - Real.pi / 4)) / Real.sin (Real.pi - Real.pi / 4) =
      1 + √2 * Real.cos x := entanglement_temperature x

example : ((3 : ℝ) + 1) / (6 * 3) = 2 / 9 ∧ ((3 : ℝ) ^ 2 - 1) / (12 * 3) = 2 / 9 := renyi_three

example :
    (1 / 3 + 1 / 3 - 1 / 6 : ℝ) = 1 / 2 ∧ (1 / 3 : ℝ) * (1 - 1 / 3) = 2 / 9 ∧
      (1 / 6 : ℝ) + 1 / 3 * (1 / 6) = 2 / 9 := star_tetrahedron_volumes

/-- info: 'FHQM.entanglement_temperature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms entanglement_temperature
