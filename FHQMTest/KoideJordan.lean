import FHQM.KoideJordan
open FHQM

/-! The spin factor: idempotents, the vacuum equation, and the square of a two-vector. -/

example (X Y : ℝ × ℝ × ℝ) :
    spinMul (spinMul X Y) (spinMul X X) = spinMul X (spinMul Y (spinMul X X)) :=
  spinMul_jordan X Y

example (X : ℝ × ℝ × ℝ) :
    spinMul X X = X ↔
      X = (0, 0, 0) ∨ X = (1, 0, 0) ∨ (X.1 = 1 / 2 ∧ X.2.1 ^ 2 + X.2.2 ^ 2 = 1 / 4) :=
  spin_idempotent_iff X

/-- info: 'FHQM.spin_idempotent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spin_idempotent_iff

example {μ κ : ℝ} (hκ : κ ≠ 0) (X : ℝ × ℝ × ℝ) (hw : X.2.1 ≠ 0 ∨ X.2.2 ≠ 0) :
    μ • X + κ • spinMul X X = 0 ↔ (μ = -2 * κ * X.1 ∧ X.1 ^ 2 = X.2.1 ^ 2 + X.2.2 ^ 2) :=
  spin_stationary_iff hκ X hw

/-- info: 'FHQM.spin_stationary_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spin_stationary_iff

example (a u v : ℝ) :
    (0 ≤ a ∧ a ^ 2 = u ^ 2 + v ^ 2) ↔
      ∃ p q : ℝ, a = (p ^ 2 + q ^ 2) / 2 ∧ u = (p ^ 2 - q ^ 2) / 2 ∧ v = p * q :=
  null_iff_outer a u v

example (p q : ℝ) (h : p ≠ 0 ∨ q ≠ 0) :
    koideQ ((p ^ 2 + q ^ 2) / 2 + 2 * ((p ^ 2 - q ^ 2) / (2 * √2)))
      ((p ^ 2 + q ^ 2) / 2 - (p ^ 2 - q ^ 2) / (2 * √2) - √3 * (p * q / √2))
      ((p ^ 2 + q ^ 2) / 2 - (p ^ 2 - q ^ 2) / (2 * √2) + √3 * (p * q / √2)) = 2 / 3 :=
  koide_of_two_vector p q h

/-- info: 'FHQM.koide_of_two_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms koide_of_two_vector

example {x y z : ℝ} (hx : x ^ 2 = x) (hy : y ^ 2 = y) (hz : z ^ 2 = z) :
    x = y ∨ x = z ∨ y = z := idempotent_spectrum_degenerate hx hy hz

example (μ κ : ℝ) (X : ℝ × ℝ × ℝ) :
    (koideF μ κ (specOf X).1 (specOf X).2.1 (specOf X).2.2 = 0 ∧
      koideF μ κ (specOf X).2.1 (specOf X).1 (specOf X).2.2 = 0 ∧
      koideF μ κ (specOf X).2.2 (specOf X).2.1 (specOf X).1 = 0) ↔
      μ • X + (3 * κ / 2) • spinMul X X = 0 := koide_vacuum_iff_spin μ κ X

/-- info: 'FHQM.koide_vacuum_iff_spin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms koide_vacuum_iff_spin
