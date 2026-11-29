import FHQM.KoideStability
open FHQM

/-! What protects the angle from radiative corrections. -/

example (c x y z : ℝ) (hc : c ≠ 0) :
    ((c * x) ^ 2 + (c * y) ^ 2 + (c * z) ^ 2) / (c * x + c * y + c * z) ^ 2 =
      (x ^ 2 + y ^ 2 + z ^ 2) / (x + y + z) ^ 2 := koide_scale_invariant c x y z hc

example (c x y z : ℝ) (hc : c ≠ 0) :
    c * x / ((c * x + c * y + c * z) / 3) - 1 = x / ((x + y + z) / 3) - 1 :=
  brannen_scale_invariant c x y z hc

example (α αF : ℝ) : -(3 * α / (2 * Real.pi)) + 3 * αF / (8 * Real.pi) = 0 ↔ α = αF / 4 :=
  sumino_cancellation α αF

/-- info: 'FHQM.sumino_cancellation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sumino_cancellation

/-- info: 'FHQM.koide_scale_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms koide_scale_invariant
