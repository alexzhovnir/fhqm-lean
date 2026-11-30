import FHQM.E8
open FHQM

example : D8 ≤ E8 := D8_le_E8
example : ∃ x ∈ E8, f x = 1 := f_primitive
example : ∃ x ∈ E8, g x = 1 := g_primitive
example : f (intVec ![1, -1, 0, 0, 0, 0, 0, 0]) = 0 := paper_primitive_witness_wrong
-- th:e8 (1) refuted: a D8 vector with odd image
example : intVec ![1, 0, 0, 0, 1, 0, 0, 0] ∈ D8 ∧ q (intVec ![1, 0, 0, 0, 1, 0, 0, 0]) ∉ Bos :=
  q_D8_not_parity
example : Bos ⊆ q '' D8 := Bos_subset_q_D8
example : ∀ x ∈ E8, IsInt (q x).1 ∧ IsInt (q x).2 := q_E8_integral
example : q '' D8 = IntPairs := q_D8_eq
example : q '' E8 = IntPairs := q_E8_eq
example : Disjoint (q '' E8) Fer := q_E8_disjoint_Fer
example : ![1/2, 1/2, 0, 0, 0, 0, 0, 0] ∉ E8 ∧ q ![1/2, 1/2, 0, 0, 0, 0, 0, 0] = (1, 0) :=
  paper_shift_not_mem
example : q ![1/2, 1/2, 1/2, -1/2, 1/2, -1/2, -1/2, -1/2] = (1, 0) := by
  simp [q, f, g]; norm_num

/-- info: 'FHQM.q_E8_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms q_E8_eq
/-- info: 'FHQM.q_D8_not_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms q_D8_not_parity
