/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import Mathlib

/-!
# FHQM: basic constants

`phi` is the golden ratio `(1 + √5)/2`, the scale constant of the FHQM mass law.
-/

namespace FHQM

/-- The golden ratio `φ = (1 + √5) / 2`. -/
noncomputable abbrev phi : ℝ := Real.goldenRatio

theorem phi_pos : 0 < phi := Real.goldenRatio_pos

theorem one_lt_phi : 1 < phi := Real.one_lt_goldenRatio

theorem phi_sq : phi ^ 2 = phi + 1 := Real.goldenRatio_sq

theorem phi_ne_zero : phi ≠ 0 := Real.goldenRatio_ne_zero

end FHQM
