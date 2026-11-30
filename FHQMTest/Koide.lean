import FHQM.Koide
open FHQM

variable (x y z : ℝ)

example (h : x + y + z ≠ 0) : 1 / 3 ≤ koideQ x y z := koide_ge_third h
example (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : 0 < x + y + z) : koideQ x y z ≤ 1 :=
  koide_le_one hx hy hz h
-- equal masses give the minimum 1/3, a single mass gives the maximum 1; 2/3 is the midpoint
example : koideQ 1 1 1 = 1 / 3 := by norm_num [koideQ]
example : koideQ 1 0 0 = 1 := by norm_num [koideQ]
example : ((1 : ℝ) / 3 + 1) / 2 = 2 / 3 := by norm_num
-- Koide ⇔ the part along the diagonal (1,1,1) equals the part orthogonal to it
example (h : x + y + z ≠ 0) : koideQ x y z = 2 / 3 ↔
    (x + y + z) ^ 2 / 3 = (x ^ 2 + y ^ 2 + z ^ 2) - (x + y + z) ^ 2 / 3 :=
  koide_iff_equal_split h
-- Koide ⇔ angle of 45° with the diagonal of the cube
example (h : 0 < x + y + z) : koideQ x y z = 2 / 3 ↔
    (x + y + z) / (Real.sqrt 3 * Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)) = Real.cos (Real.pi / 4) :=
  koide_iff_angle h
-- three-fold (Z₃) parametrization always satisfies Koide, for every angle θ
example (M θ : ℝ) (hM : M ≠ 0) :
    koideQ (M * (1 + Real.sqrt 2 * Real.cos θ))
      (M * (1 + Real.sqrt 2 * Real.cos (θ + 2 * Real.pi / 3)))
      (M * (1 + Real.sqrt 2 * Real.cos (θ + 4 * Real.pi / 3))) = 2 / 3 :=
  brannen_koide M θ hM

/-- info: 'FHQM.koide_iff_angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms koide_iff_angle
/-- info: 'FHQM.brannen_koide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms brannen_koide
