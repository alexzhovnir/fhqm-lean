import FHQM.FlavourStarTetrahedron
open FHQM

example (v : ℝ × ℝ × ℝ) : parity3 (cubeT v) = parity3 v := cubeT_parity v
example (v : ℝ × ℝ × ℝ) : parity3 (cubeS v) = parity3 v := cubeS_parity v
example (v : ℝ × ℝ × ℝ) : parity3 (cubeU v) = -parity3 v := cubeU_parity v

/-- info: 'FHQM.cubeU_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cubeU_parity

example : cubeT (cubeS (1, 2, 3)) ≠ cubeS (cubeT (1, 2, 3)) := cube_rotations_noncommute
