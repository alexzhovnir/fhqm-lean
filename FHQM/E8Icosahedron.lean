/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.E8Ising

/-!
# `E₈` as the triple `(2, 3, 5)` of the icosahedron

The rotation group of the icosahedron has axes of orders `2` (through edges), `3` (through
faces) and `5` (through vertices). The `E₈` Dynkin diagram is the star-shaped graph with three
arms of `2 - 1`, `3 - 1` and `5 - 1` nodes; `(2,3,4)` gives `E₇` (octahedron) and `(2,3,3)` gives
`E₆` (tetrahedron). This is the classical McKay / ADE correspondence.

Proved here: the graph `e8AdjZ` of `FHQM.E8Ising` is exactly this star (`e8Adj_is_star`,
`e8_star_covers`), its arm data is `[2, 3, 5]` (`e8_arms_pqr`), which is Mathlib's
`ADEInequality.E8`, with `1/2 + 1/3 + 1/5 = 31/30 > 1`. The Coxeter number is `2·3·5 = 30`, the
`30` of the eigenvalue `2cos(π/30)` in `zam_eigen`.

Not formalized: the icosahedron itself and its rotation group (isomorphic to `A₅`), and the McKay
correspondence as a theorem; here the link to the icosahedron is the numerical triple only.
-/

namespace FHQM

/-- Centre of the `E₈` star: particle 8. -/
def e8Centre : Fin 8 := 7

/-- The three arms, listed from the centre outwards: particles `4`; `6, 2`; `7, 5, 3, 1`. -/
def e8Arms : List (List (Fin 8)) := [[3], [5, 1], [6, 4, 2, 0]]

/-- Edges of one arm attached to the centre `c`. -/
def armEdges (c : Fin 8) (a : List (Fin 8)) : List (Fin 8 × Fin 8) := (c :: a).zip a

/-- All edges of the star. -/
def e8StarEdges : List (Fin 8 × Fin 8) := e8Arms.flatMap (armEdges e8Centre)

theorem e8Adj_is_star :
    ∀ i j : Fin 8, e8AdjZ i j = 1 ↔ ((i, j) ∈ e8StarEdges ∨ (j, i) ∈ e8StarEdges) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [e8AdjZ, e8StarEdges, e8Arms, armEdges, e8Centre]

theorem e8_star_covers :
    (e8Centre :: e8Arms.flatten).Nodup ∧ (e8Centre :: e8Arms.flatten).length = 8 := by
  decide

theorem e8_arms_pqr : e8Arms.map (fun a => a.length + 1) = [2, 3, 5] := rfl

theorem e8_pqr_mathlib : ADEInequality.E8 = {2, 3, 5} := rfl

theorem e8_sumInv : ADEInequality.sumInv ADEInequality.E8 = 31 / 30 := by
  rw [e8_pqr_mathlib, ADEInequality.sumInv_pqr]
  norm_num

end FHQM
