import FHQM.FlavourHexagon
open FHQM

/-! Masses and mixing on one stage. -/

example {x y z : ℝ} (h : x + y + z ≠ 0) :
    koideQ x y z = 2 / 3 ↔ tbmW2 x y z = tbmW1 x y z + tbmW3 x y z := koide_iff_tbm_weights h

/-- info: 'FHQM.koide_iff_tbm_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms koide_iff_tbm_weights

example (a s t : ℝ) :
    tbmW1 (a + 2 * s) (a - s - √3 * t) (a - s + √3 * t) = 6 * s ^ 2 ∧
      tbmW2 (a + 2 * s) (a - s - √3 * t) (a - s + √3 * t) = 3 * a ^ 2 ∧
      tbmW3 (a + 2 * s) (a - s - √3 * t) (a - s + √3 * t) = 6 * t ^ 2 := tbm_weights_circ a s t

example (t12 t13 t23 δ : ℝ) :
    Complex.normSq (pmns t12 t13 t23 δ 0 0) = 2 / 3 ↔
      jumpE (Complex.normSq (pmns t12 t13 t23 δ 0 0), Complex.normSq (pmns t12 t13 t23 δ 1 0),
        Complex.normSq (pmns t12 t13 t23 δ 2 0)) =
      (Complex.normSq (pmns t12 t13 t23 δ 0 0), Complex.normSq (pmns t12 t13 t23 δ 1 0),
        Complex.normSq (pmns t12 t13 t23 δ 2 0)) := tm1_iff_on_jump_side t12 t13 t23 δ

/-- info: 'FHQM.tm1_iff_on_jump_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tm1_iff_on_jump_side

example : Real.sin (Real.pi / 12) ^ 2 / 3 = (2 - √3) / 12 := tm1_pi_div_twelve
