import FHQM.KoideHexagon
open FHQM

/-! The Koide form, its six integral reflections and the right-angled hexagon. -/

example {x y z : ℝ} (h : x + y + z ≠ 0) : koideQ x y z = 2 / 3 ↔ kform (x, y, z) = 0 :=
  koide_iff_kform_zero h

example (v : ℝ × ℝ × ℝ) :
    kform (flipE v) = kform v ∧ kform (flipM v) = kform v ∧ kform (flipT v) = kform v :=
  flip_kform v

example (v : ℝ × ℝ × ℝ) :
    kform (jumpE v) = kform v ∧ kform (jumpM v) = kform v ∧ kform (jumpT v) = kform v :=
  jump_kform v

example {x y z : ℝ} (h : kform (x, y, z) = 0) : kform (x, y, 4 * (x + y) - z) = 0 :=
  vieta_other_root h

example (v : ℝ × ℝ × ℝ) :
    flipE (jumpM v) = jumpM (flipE v) ∧ flipE (jumpT v) = jumpT (flipE v) ∧
    flipM (jumpE v) = jumpE (flipM v) ∧ flipM (jumpT v) = jumpT (flipM v) ∧
    flipT (jumpE v) = jumpE (flipT v) ∧ flipT (jumpM v) = jumpM (flipT v) := flip_jump_comm v

/-- info: 'FHQM.flip_jump_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms flip_jump_comm

example (v : ℝ × ℝ × ℝ) :
    swapC (flipE (swapC v)) = jumpE v ∧ swapC (flipM (swapC v)) = jumpM v ∧
      swapC (flipT (swapC v)) = jumpT v := swapC_flip v

example :
    flipE (jumpE (cubeT (2 - 3 * phi, 47 - 21 * phi, 11))) =
      (phi ^ 4) • ((2 - 3 * phi, 47 - 21 * phi, 11) : ℝ × ℝ × ℝ) ∧
    kform (2 - 3 * phi, 47 - 21 * phi, 11) = 0 := unit_golden

/-- info: 'FHQM.unit_golden' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unit_golden

example : kform (3 * phi - 1, 11, 26 + 21 * phi) = 0 ∧ 0 < 3 * phi - 1 ∧
    koideQ (3 * phi - 1) 11 (26 + 21 * phi) = 2 / 3 := golden_koide_triple

example {a b c : ℝ} (h : kform (a, b, c) = 0) : kform (b, c, 4 * (b + c) - a) = 0 :=
  koide_chain_step h

example (w : ℝ × ℝ × ℝ) :
    (∀ v : ℝ × ℝ × ℝ, inKoideCone v → 0 ≤ v.1 * w.1 + v.2.1 * w.2.1 + v.2.2 * w.2.2) ↔
      inKoideCone w := koide_cone_self_dual w

/-- info: 'FHQM.koide_cone_self_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms koide_cone_self_dual

example {v w : ℝ × ℝ × ℝ} (hv : inKoideCone v) (hw : inKoideCone w) :
    0 ≤ kB v w ∧ kform v * kform w ≤ kB v w ^ 2 := kB_reverse_cauchy_schwarz hv hw

/-- info: 'FHQM.kB_reverse_cauchy_schwarz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kB_reverse_cauchy_schwarz
