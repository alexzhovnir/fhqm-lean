/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.KoidePMNS

/-!
# What protects the angle from radiative corrections

One-loop corrections to the charged-lepton masses depend on the mass only through its logarithm
(Sumino, arXiv:0812.2090, eqs. (2) and (9); read): QED gives `−(3α/2π) ln m`, the gauge bosons of the
family symmetry give `+(3α_F/8π) ln m`, the rest is a common factor.

* `koide_scale_invariant`: a common factor changes neither Koide's ratio …
* `brannen_scale_invariant`: … nor the shape of the triple (the normalised deviations
  `x_k / mean − 1`), hence not Brannen's angle.
* `sumino_cancellation`: the two logarithms cancel iff `α = α_F/4`.

So when the cancellation holds, all mass ratios are kept and the angle is protected by the same
condition as Koide's ratio; no separate mechanism is needed. Numbers: section DD of
`scripts/koide_bridges.py`.
-/

namespace FHQM

/-- A common factor does not change Koide's ratio of the roots. -/
theorem koide_scale_invariant (c x y z : ℝ) (hc : c ≠ 0) :
    ((c * x) ^ 2 + (c * y) ^ 2 + (c * z) ^ 2) / (c * x + c * y + c * z) ^ 2 =
      (x ^ 2 + y ^ 2 + z ^ 2) / (x + y + z) ^ 2 := by
  rw [show (c * x) ^ 2 + (c * y) ^ 2 + (c * z) ^ 2 = c ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) by ring,
    show (c * x + c * y + c * z) ^ 2 = c ^ 2 * (x + y + z) ^ 2 by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hc)

/-- A common factor does not change the normalised deviation of a root from the mean, so the shape
of the triple and Brannen's angle are unchanged. -/
theorem brannen_scale_invariant (c x y z : ℝ) (hc : c ≠ 0) :
    c * x / ((c * x + c * y + c * z) / 3) - 1 = x / ((x + y + z) / 3) - 1 := by
  rw [show (c * x + c * y + c * z) / 3 = c * ((x + y + z) / 3) by ring]
  rw [mul_div_mul_left _ _ hc]

/-- **Sumino's cancellation.** The logarithmic terms of the QED correction and of the family-gauge
correction cancel iff `α = α_F/4`. -/
theorem sumino_cancellation (α αF : ℝ) :
    -(3 * α / (2 * Real.pi)) + 3 * αF / (8 * Real.pi) = 0 ↔ α = αF / 4 := by
  have hπ : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  constructor
  · intro h
    field_simp at h
    linarith
  · rintro rfl
    field_simp
    ring

end FHQM
