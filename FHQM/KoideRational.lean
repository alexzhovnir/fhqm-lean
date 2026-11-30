/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.KoideStarTetrahedron

/-!
# Koide's relation has no rational solutions

For the square roots `x, y, z` of three masses Koide's relation `x² + y² + z² = (2/3)(x + y + z)²`
is the quadratic form `x² + y² + z² = 4(xy + yz + zx)`. It has no integer solution except
`(0, 0, 0)`, hence no rational one: the square roots of three masses obeying Koide's relation are
never in rational ratios, and no spectrum given by integer "quantum numbers" satisfies it.

Proof. From the relation, `(z − 2(x + y))² = 3(x² + 4xy + y²)`. A sum of two squares divisible by
`3` has both terms divisible by `3` (`three_dvd_of_sq_add_sq`), so the equation descends to
`y² + k² = 3u²`, which has only the zero solution (`sq_add_sq_eq_three_mul_sq`, by infinite
descent).

* `three_dvd_of_sq_add_sq`
* `sq_add_sq_eq_three_mul_sq`
* `koide_no_integer_solution`
-/

namespace FHQM

/-- If `3` divides a sum of two squares, it divides both numbers. -/
theorem three_dvd_of_sq_add_sq (a b : ℤ) (h : (3 : ℤ) ∣ a ^ 2 + b ^ 2) :
    (3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b := by
  obtain ⟨c, hc⟩ := h
  have ha := Int.emod_add_mul_ediv a 3
  have hb := Int.emod_add_mul_ediv b 3
  have ha1 : 0 ≤ a % 3 := Int.emod_nonneg a (by norm_num)
  have ha2 : a % 3 < 3 := Int.emod_lt_of_pos a (by norm_num)
  have hb1 : 0 ≤ b % 3 := Int.emod_nonneg b (by norm_num)
  have hb2 : b % 3 < 3 := Int.emod_lt_of_pos b (by norm_num)
  generalize a % 3 = r at ha ha1 ha2
  generalize a / 3 = p at ha
  generalize b % 3 = s at hb hb1 hb2
  generalize b / 3 = q at hb
  subst ha
  subst hb
  have key : r ^ 2 + s ^ 2 = 3 * (c - 2 * r * p - 3 * p ^ 2 - 2 * s * q - 3 * q ^ 2) := by
    linear_combination hc
  obtain ⟨t, ht⟩ : ∃ t : ℤ, r ^ 2 + s ^ 2 = 3 * t := ⟨_, key⟩
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  have hs : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  rcases hr with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl
  · exact ⟨⟨p, by ring⟩, ⟨q, by ring⟩⟩
  all_goals (exfalso; norm_num at ht; omega)

/-- Infinite descent: `y² + k² = 3u²` has only the zero solution. -/
theorem sq_add_sq_eq_three_mul_sq_aux :
    ∀ n : ℕ, ∀ y k u : ℤ, y.natAbs + k.natAbs + u.natAbs ≤ n →
      y ^ 2 + k ^ 2 = 3 * u ^ 2 → y = 0 ∧ k = 0 ∧ u = 0 := by
  intro n
  induction n with
  | zero =>
    intro y k u hn _
    refine ⟨by omega, by omega, by omega⟩
  | succ n ih =>
    intro y k u hn h
    obtain ⟨⟨y', hy⟩, ⟨k', hk⟩⟩ := three_dvd_of_sq_add_sq y k ⟨u ^ 2, h⟩
    subst hy
    subst hk
    have h3 : (3 : ℤ) * (u ^ 2 + 0 ^ 2) = 3 * (3 * (y' ^ 2 + k' ^ 2)) := by
      linear_combination (-1 : ℤ) * h
    have hu0 : (3 : ℤ) ∣ u ^ 2 + 0 ^ 2 :=
      ⟨y' ^ 2 + k' ^ 2, mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by norm_num) h3⟩
    obtain ⟨u', hu⟩ := (three_dvd_of_sq_add_sq u 0 hu0).1
    subst hu
    have h9 : (9 : ℤ) * (y' ^ 2 + k' ^ 2) = 9 * (3 * u' ^ 2) := by
      linear_combination h
    have h' : y' ^ 2 + k' ^ 2 = 3 * u' ^ 2 := mul_left_cancel₀ (by norm_num) h9
    obtain ⟨a, b, c⟩ := ih y' k' u' (by omega) h'
    subst a
    subst b
    subst c
    refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem sq_add_sq_eq_three_mul_sq (y k u : ℤ) (h : y ^ 2 + k ^ 2 = 3 * u ^ 2) :
    y = 0 ∧ k = 0 ∧ u = 0 :=
  sq_add_sq_eq_three_mul_sq_aux _ y k u le_rfl h

/-- **Koide's relation has no integer solution except zero.** -/
theorem koide_no_integer_solution (x y z : ℤ)
    (h : x ^ 2 + y ^ 2 + z ^ 2 = 4 * (x * y + y * z + z * x)) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have hw : (z - 2 * (x + y)) ^ 2 + 0 ^ 2 = 3 * (x ^ 2 + 4 * x * y + y ^ 2) := by
    linear_combination h
  obtain ⟨k, hk⟩ := (three_dvd_of_sq_add_sq (z - 2 * (x + y)) 0 ⟨_, hw⟩).1
  rw [hk] at hw
  have h1 : (3 : ℤ) * (3 * k ^ 2) = 3 * (x ^ 2 + 4 * x * y + y ^ 2) := by
    linear_combination hw
  have h1' : 3 * k ^ 2 = x ^ 2 + 4 * x * y + y ^ 2 := mul_left_cancel₀ (by norm_num) h1
  have hx : (x + 2 * y) ^ 2 + 0 ^ 2 = 3 * (k ^ 2 + y ^ 2) := by
    linear_combination (-1 : ℤ) * h1'
  obtain ⟨u, hu⟩ := (three_dvd_of_sq_add_sq (x + 2 * y) 0 ⟨_, hx⟩).1
  rw [hu] at hx
  have h2 : (3 : ℤ) * (y ^ 2 + k ^ 2) = 3 * (3 * u ^ 2) := by
    linear_combination (-1 : ℤ) * hx
  have h2' : y ^ 2 + k ^ 2 = 3 * u ^ 2 := mul_left_cancel₀ (by norm_num) h2
  obtain ⟨hy0, hk0, hu0⟩ := sq_add_sq_eq_three_mul_sq y k u h2'
  subst hy0
  subst hk0
  subst hu0
  refine ⟨by omega, rfl, by omega⟩

end FHQM
