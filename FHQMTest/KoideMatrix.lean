import FHQM.KoideMatrix
open FHQM

-- eigenvalues of a three-fold symmetric (circulant) matrix: a + c cos(θ + 2πk/3)
example (a c θ : ℝ) (ha : a ≠ 0) :
    koideQ (a + c * Real.cos θ) (a + c * Real.cos (θ + 2 * Real.pi / 3))
      (a + c * Real.cos (θ + 4 * Real.pi / 3)) = (1 + c ^ 2 / (2 * a ^ 2)) / 3 :=
  koideQ_threefold a c θ ha
-- Koide ⇔ the symmetry-breaking amplitude is exactly √2 times the symmetric part
example (a c θ : ℝ) (ha : a ≠ 0) :
    koideQ (a + c * Real.cos θ) (a + c * Real.cos (θ + 2 * Real.pi / 3))
      (a + c * Real.cos (θ + 4 * Real.pi / 3)) = 2 / 3 ↔ c ^ 2 = 2 * a ^ 2 :=
  threefold_koide_iff a c θ ha
-- unbroken three-fold symmetry (c = 0) gives the minimum 1/3, not 2/3
example (a θ : ℝ) (ha : a ≠ 0) :
    koideQ (a + 0 * Real.cos θ) (a + 0 * Real.cos (θ + 2 * Real.pi / 3))
      (a + 0 * Real.cos (θ + 4 * Real.pi / 3)) = 1 / 3 := by
  rw [koideQ_threefold a 0 θ ha]; norm_num
-- no integer (hence no rational) triple of square roots satisfies Koide exactly
example (x y z : ℤ) (h : 3 * (x ^ 2 + y ^ 2 + z ^ 2) = 2 * (x + y + z) ^ 2) :
    x = 0 ∧ y = 0 ∧ z = 0 := koide_no_integer_points x y z h

/-- info: 'FHQM.koide_no_integer_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms koide_no_integer_points
/-- info: 'FHQM.threefold_koide_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms threefold_koide_iff
