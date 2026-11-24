/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.Basic

/-!
# The φ–π exponential is an ordinary exponential

The "φ–π softmax" of the `fhuft` repository replaces `exp z` by
`fexp z = exp (a z) · φ^(b z) · π^(c z)`. Since `φ^(b z) = exp (b · log φ · z)` and
`π^(c z) = exp (c · log π · z)`, this is `exp (k z)` with `k = a + b log φ + c log π`
(`fexp_eq_exp`), so the φ–π softmax is the usual softmax at inverse temperature `k`
(`phiPiSoftmax_eq`).
-/

namespace FHQM
open Real

/-- The φ–π exponential. -/
noncomputable def fexp (a b c z : ℝ) : ℝ := exp (a * z) * phi ^ (b * z) * π ^ (c * z)

theorem fexp_eq_exp (a b c z : ℝ) :
    fexp a b c z = exp ((a + b * log phi + c * log π) * z) := by
  have hphi : 0 < phi := by unfold phi; positivity
  rw [fexp, rpow_def_of_pos hphi, rpow_def_of_pos pi_pos, ← exp_add, ← exp_add]
  congr 1
  ring

/-- The φ–π softmax of finitely many scores equals the ordinary softmax of the scores
multiplied by `k = a + b log φ + c log π`. -/
theorem phiPiSoftmax_eq {ι : Type*} (s : Finset ι) (a b c : ℝ) (z : ι → ℝ) (i : ι) :
    fexp a b c (z i) / ∑ j ∈ s, fexp a b c (z j) =
      exp ((a + b * log phi + c * log π) * z i) /
        ∑ j ∈ s, exp ((a + b * log phi + c * log π) * z j) := by
  simp only [fexp_eq_exp]

end FHQM
