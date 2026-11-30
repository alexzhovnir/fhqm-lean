import FHQM.DescartesStar
open FHQM

/-! Descartes' circle form of four numbers and the star tetrahedron. -/

example (k : ℝ × ℝ × ℝ × ℝ) :
    dform (dJump1 k) = dform k ∧ dform (dJump2 k) = dform k ∧ dform (dJump3 k) = dform k ∧
      dform (dJump4 k) = dform k := dform_jump k

example (k : ℝ × ℝ × ℝ × ℝ) :
    dform (dFlip1 k) = dform k ∧ dform (dFlip2 k) = dform k ∧ dform (dFlip3 k) = dform k ∧
      dform (dFlip4 k) = dform k := dform_flip k

example (k : ℝ × ℝ × ℝ × ℝ) : dFlip1 (dJump2 k) = dJump2 (dFlip1 k) :=
  (dFlip_dJump_comm k).1

example :
    dform (1, 1, 1, 3 + 2 * √3) = 0 ∧ dJump4 (1, 1, 1, 3 + 2 * √3) = (1, 1, 1, 3 - 2 * √3) ∧
      dform (1, 1, 1, 3 - 2 * √3) = 0 := descartes_soddy

/-- info: 'FHQM.dFlip_dJump_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dFlip_dJump_comm

example (a b c d : ℝ) :
    dform (a, b, c, d) = 0 ↔
      (a - (a + b + c + d) / 4) ^ 2 + (b - (a + b + c + d) / 4) ^ 2 +
        (c - (a + b + c + d) / 4) ^ 2 + (d - (a + b + c + d) / 4) ^ 2 =
        (2 * ((a + b + c + d) / 4)) ^ 2 := descartes_iff_midsphere a b c d

/-- info: 'FHQM.descartes_iff_midsphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms descartes_iff_midsphere

example (k : ℝ × ℝ × ℝ × ℝ) : dSwap (dFlip1 (dSwap k)) = dJump1 k := (dSwap_flip k).1

example (k : ℝ × ℝ × ℝ × ℝ) : dB k (-2, 2, 2, 2) = 8 * k.1 := (star_polar k).1

example : dform (-1, 2, 2, 3) = 0 ∧ dJump1 (-1, 2, 2, 3) = (15, 2, 2, 3) ∧
    dform (15, 2, 2, 3) = 0 := descartes_example
