import FHQM.E8Alt
open FHQM

example : qAlt '' D8 = Bos := qAlt_D8
example : qAlt '' {x | x ∈ E8 ∧ x ∉ D8} = {p | ∃ z : ℤ × ℤ, z ∉ L ∧ p = ((z.1 : ℚ), (z.2 : ℚ))} :=
  qAlt_halfE8
example : qAlt '' E8 = IntPairs := qAlt_E8
example : qAlt ![1/2, 1/2, 1/2, 1/2, 1/2, 1/2, 1/2, 1/2] = (1, 0) := by simp [qAlt]; norm_num
example : ((1 : ℤ), (0 : ℤ)) ∉ L := by rw [mem_L]; decide

/-- info: 'FHQM.qAlt_halfE8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms qAlt_halfE8
