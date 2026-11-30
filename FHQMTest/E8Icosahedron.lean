import FHQM.E8Icosahedron
open FHQM

-- the E₈ graph is a star with three arms of 1, 2 and 4 nodes around the centre (particle 8)
example : ∀ i j : Fin 8, e8AdjZ i j = 1 ↔ ((i, j) ∈ e8StarEdges ∨ (j, i) ∈ e8StarEdges) :=
  e8Adj_is_star
example : (e8Centre :: e8Arms.flatten).Nodup ∧ (e8Centre :: e8Arms.flatten).length = 8 :=
  e8_star_covers
-- arm lengths + 1 are the rotation orders 2, 3, 5 of the icosahedron
example : e8Arms.map (fun a => a.length + 1) = [2, 3, 5] := e8_arms_pqr
example : ADEInequality.E8 = {2, 3, 5} := e8_pqr_mathlib
example : ADEInequality.sumInv ADEInequality.E8 = 31 / 30 := e8_sumInv
example : ADEInequality.Admissible ADEInequality.E8 := ADEInequality.admissible_E8
-- Coxeter number of E₈
example : 2 * 3 * 5 = 30 := by norm_num

/-- info: 'FHQM.e8Adj_is_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms e8Adj_is_star
