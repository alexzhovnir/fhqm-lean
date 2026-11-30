/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.FlavourColumn

/-!
# The star tetrahedron (stella octangula) and the two cube patterns

The eight vertices `(±1, ±1, ±1)` of the cube split into two regular tetrahedra: the vertices with
`x·y·z = 1` and those with `x·y·z = -1`.  Together they form the star tetrahedron.

* `cubeT_parity`, `cubeS_parity`: the three-fold rotation about `(1,1,1)` and the two-fold rotation
  about `(1,0,0)` keep the product `x·y·z`, so they map each tetrahedron to itself — they belong
  to the tetrahedral group `A₄`;
* `cubeU_parity`: the two-fold rotation about the edge axis `(0,1,1)` changes the sign of
  `x·y·z`, so it exchanges the two tetrahedra — it belongs to the cube group `S₄` but not to `A₄`;
* `cubeU_swaps`: explicitly, `(1,1,1) ↦ (-1,1,1)`;
* `cube_rotations_noncommute`: the order of two rotations matters — the group of the star
  tetrahedron is non-abelian, the finite counterpart of the non-abelian gauge groups of
  Yang–Mills theory.

In the flavour patterns of `FlavourAxes`, the trimaximal column `1/3` (TM2) comes from `cubeS`,
a symmetry of a single tetrahedron, while the column `2/3` (TM1) comes from `cubeU`, the rotation
that exchanges the two tetrahedra of the star.
-/

namespace FHQM

/-- The product of the coordinates: `+1` on one tetrahedron of the cube, `-1` on the other. -/
def parity3 (v : ℝ × ℝ × ℝ) : ℝ := v.1 * v.2.1 * v.2.2

theorem cubeT_parity (v : ℝ × ℝ × ℝ) : parity3 (cubeT v) = parity3 v := by
  simp only [parity3, cubeT]; ring

theorem cubeS_parity (v : ℝ × ℝ × ℝ) : parity3 (cubeS v) = parity3 v := by
  simp only [parity3, cubeS]; ring

theorem cubeU_parity (v : ℝ × ℝ × ℝ) : parity3 (cubeU v) = -parity3 v := by
  simp only [parity3, cubeU]; ring

theorem cubeU_swaps : cubeU (1, 1, 1) = (-1, 1, 1) ∧ parity3 (1, 1, 1) = 1 ∧ parity3 (-1, 1, 1) = -1 := by
  simp [cubeU, parity3]

/-- Rotations of the cube do not commute: `T ∘ S ≠ S ∘ T`. -/
theorem cube_rotations_noncommute : cubeT (cubeS (1, 2, 3)) ≠ cubeS (cubeT (1, 2, 3)) := by
  simp [cubeT, cubeS]
  norm_num

end FHQM
