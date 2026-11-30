import FHQM.FlavourEdgeAngle
open FHQM Matrix

/-! The edge axis of the cube leaves the mixing angle free (the model of R. Krishnan). -/

example (M : Matrix (Fin 3) (Fin 3) ℝ) (h : edgeRot * M = M * edgeRot) :
    M *ᵥ ![1, 0, 1] = (M 0 0 + M 0 2) • ![1, 0, 1] := edge_invariant_eigen M h

/-- info: 'FHQM.edge_invariant_eigen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms edge_invariant_eigen

example (α : ℝ) : edgeRot * edgeTheta α * edgeRot = edgeTheta α := edgeTheta_invariant α

/-- info: 'FHQM.edgeTheta_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms edgeTheta_invariant

example (α : ℝ) : edgeTheta α *ᵥ ![1, 0, 1] = (-(2 * Real.cos α)) • ![1, 0, 1] := edgeTheta_axis α

example (h : ℝ) :
    edgeTheta (2 * h) *ᵥ ![√2 / 2 * Real.sin h, Real.cos h, -(√2 / 2 * Real.sin h)] =
      (Real.cos (2 * h) - 1) • ![√2 / 2 * Real.sin h, Real.cos h, -(√2 / 2 * Real.sin h)] :=
  edgeTheta_minus h

example (h : ℝ) :
    edgeTheta (2 * h) *ᵥ ![-(√2 / 2 * Real.cos h), Real.sin h, √2 / 2 * Real.cos h] =
      (Real.cos (2 * h) + 1) • ![-(√2 / 2 * Real.cos h), Real.sin h, √2 / 2 * Real.cos h] :=
  edgeTheta_plus h

/-- info: 'FHQM.edgeTheta_plus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms edgeTheta_plus

example (h : ℝ) :
    (-(√2 / 2 * Real.cos h) + Real.sin h + √2 / 2 * Real.cos h) ^ 2 / 3 = Real.sin h ^ 2 / 3 :=
  edgePlus_sum h

example (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1 / 3) : ∃ h : ℝ, Real.sin h ^ 2 / 3 = p :=
  edge_angle_free p h0 h1

/-- info: 'FHQM.edge_angle_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms edge_angle_free

example (κ : ℝ) (h0 : -1 ≤ κ) (h1 : κ ≤ 8) : (√(8 - κ) / 3) ^ 2 + (√(1 + κ) / 3) ^ 2 = 1 :=
  krishnan_potential_circle κ h0 h1

example :
    √(8 - 23 / 4) / 3 = Real.sin (Real.pi / 6) ∧ √(1 + 23 / 4) / 3 = Real.cos (Real.pi / 6) :=
  krishnan_potential_tuning

/-- info: 'FHQM.krishnan_potential_tuning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms krishnan_potential_tuning

example :
    Real.cos (Real.pi / 12) ^ 2 / 3 / (1 - Real.sin (Real.pi / 12) ^ 2 / 3) =
      (2 + √3) / (10 + √3) := krishnan_theta12

/-- info: 'FHQM.krishnan_theta12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms krishnan_theta12

example : (√3 / 2 - 1) / (√3 / 2 + 1) = -((2 - √3) / (2 + √3)) := krishnan_eigen_ratio

example (r m : ℝ) :
    -2 * ((-√3 + r) / m) + (1 + 3 * √3 / 2) * ((√3 / 2 - 1 + r) / m)
      + (1 - 3 * √3 / 2) * ((√3 / 2 + 1 + r) / m) = 0 := krishnan_sum_rule r m
