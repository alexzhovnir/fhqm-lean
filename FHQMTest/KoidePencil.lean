import FHQM.KoidePencil
open FHQM Matrix

/-! Lobachevsky, Descartes and the third member: Soddy and the lattice of the Flower of Life. -/

example (c x y z : ℝ) : pencil c (c * (y + z) - x) y z = pencil c x y z := pencil_jump c x y z

example (c x y z : ℝ) (hs : x + y + z ≠ 0) (hc : c + 2 ≠ 0) :
    pencil c x y z = 0 ↔ koideQ x y z = c / (c + 2) := pencil_Q c x y z hs hc

/-- info: 'FHQM.pencil_Q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pencil_Q

example (x y z : ℝ) : pencil 4 x y z = -kform (x, y, z) := pencil_four x y z

example (p q r : ℝ) :
    pencil 2 (p ^ 2) (q ^ 2) (r ^ 2) = -((p + q + r) * (-p + q + r) * (p - q + r) * (p + q - r)) :=
  pencil_two_heron p q r

example (x y z : ℝ) : pencil 1 x y z = 0 ↔ x = y ∧ y = z := pencil_one_zero_iff x y z

example (x y z : ℂ) :
    x ^ 2 + y ^ 2 + z ^ 2 - (x * y + y * z + z * x) =
      (x + omega * y + omega ^ 2 * z) * (x + omega ^ 2 * y + omega * z) := equilateral_factor x y z

/-- info: 'FHQM.equilateral_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms equilateral_factor

example (c : ℝ) : (pairJump c).trace = c ^ 2 - 2 := pairJump_trace c
example (c : ℝ) : (pairJump c).det = 1 := pairJump_det c
example : pairJump 1 * pairJump 1 * pairJump 1 = 1 ∧ pairJump 1 ≠ 1 := pairJump_one_order_three
example : (pairJump 2 - 1) * (pairJump 2 - 1) = 0 ∧ pairJump 2 ≠ 1 := pairJump_two_parabolic
example : pairJump 4 *ᵥ ![2 + √3, 1] = (7 + 4 * √3) • ![2 + √3, 1] := pairJump_four_hyperbolic

/-- info: 'FHQM.pairJump_one_order_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pairJump_one_order_three

/-- info: 'FHQM.pairJump_four_hyperbolic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pairJump_four_hyperbolic

example : (flowerT - 1) * (flowerT - 1) = 0 := flowerT_sq
example (n : ℕ) : flowerT ^ n = 1 + (n : ℤ) • (flowerT - 1) := flowerT_pow n

/-- info: 'FHQM.flowerT_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms flowerT_pow

example (a b c d e f : ℝ) : sform (b + c + d + e + f - a) b c d e f = sform a b c d e f :=
  sform_jump₁ a b c d e f

example (s : ℝ) (p : ℝ × ℝ) : sixStep s (sixStep s (sixStep s p)) = p := six_jump_order_three s p

/-- info: 'FHQM.six_jump_order_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms six_jump_order_three

example (a b c d e : ℝ) :
    sform a b c d e 0 = 2 * ((a + b + c + d + e) ^ 2 - 3 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2)) :=
  sform_soddy a b c d e

example (a b c : ℝ) : sform a b c a b c = 4 * kform (a, b, c) := sform_doubled a b c

example (a b c d e f : ℝ) :
    sform a b c d e f = -4 * pencil 1 a b c + 4 * (d + e + f) * (a + b + c)
      + 2 * (d + e + f) ^ 2 - 6 * (d ^ 2 + e ^ 2 + f ^ 2) := sform_flower a b c d e f

/-- info: 'FHQM.sform_soddy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sform_soddy

example : soddyForm 1 1 1 0 0 = 0 ∧ soddyForm 1 1 1 0 3 = 0 := soddy_three_on_table
example : soddyForm 0 1 1 (2 + √3) (2 + √3) = 0 := soddy_koide_table
example : (1 : ℝ) + (2 - √3) ^ 2 = 4 * (2 - √3) := table_radius
example : kform (0, 1, 2 + √3) = 0 := massless_koide_triple

/-- info: 'FHQM.soddy_koide_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms soddy_koide_table

example (x y z : ℝ) (h : x + y + z = 1) (hQ : koideQ x y z = 2 / 3) :
    ((x - 1 / 3) ^ 2 + (y - 1 / 3) ^ 2 + (z - 1 / 3) ^ 2) ^ 2 = (1 / 6) * (2 / 3) :=
  koide_circle_mean x y z h hQ

/-- info: 'FHQM.koide_circle_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms koide_circle_mean
