import FHQM.KoideRational
open FHQM

/-! Koide's relation has no integer (hence no rational) solution except zero. -/

example (x y z : ℤ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 4 * (x * y + y * z + z * x)) :
    x = 0 ∧ y = 0 ∧ z = 0 := koide_no_integer_solution x y z h

example (y k u : ℤ) (h : y ^ 2 + k ^ 2 = 3 * u ^ 2) : y = 0 ∧ k = 0 ∧ u = 0 :=
  sq_add_sq_eq_three_mul_sq y k u h

/-- info: 'FHQM.koide_no_integer_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms koide_no_integer_solution
