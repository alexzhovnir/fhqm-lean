/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.Koide

/-!
# Koide relation and three-fold symmetry: what symmetry does and does not fix

Background (formalized in `KoideTriality`, not here): a Hermitian circulant `3 × 3` matrix (three-
fold cyclic symmetry, as for the three legs of the `D₄` diagram permuted by triality) has
eigenvalues `λₖ = a + c·cos(θ + 2πk/3)`, where `a` is the diagonal entry and `c, θ` are twice the
modulus and the phase of the complex off-diagonal entry. (A *real symmetric* circulant has no phase
and two equal eigenvalues.) The theorems below are scalar identities about three numbers of this form;
the matrices and their eigenvectors are formalized in `KoideTriality`. Reading `λₖ = √mₖ`:

* `koideQ_threefold`: `Q = (1 + c²/(2a²)) / 3` — it depends only on the ratio `c/a`, not on `θ`;
* `threefold_koide_iff`: `Q = 2/3 ⇔ c² = 2a²` (for the Hermitian circulant this says that the
  squared Frobenius norm of the off-diagonal part, `3c²/2`, equals that of the diagonal part,
  `3a²` — an interpretation, not a Lean statement);
* unbroken symmetry (`c = 0`) gives `Q = 1/3` (equal masses), not `2/3`.

So three-fold symmetry (cyclic, `S₃`, or triality) fixes the *form* of the spectrum but leaves
`Q` free in `[1/3, 1]`: the Koide value needs one extra condition, "symmetric part and
symmetry-breaking part have equal weight", which the symmetry itself does not supply.

* `koide_massless_point`, `koide_all_pos`: on the Koide circle the lightest mass vanishes exactly at
  `θ = π/12` (15°) and all three are positive for `0 ≤ θ < π/12`; the lepton angle `≈ 2/9`
  (12.7°) lies just inside, so "why `2/9`" and "why is the electron so light" are one question.
* `koide_no_integer_points`: the cone `Q = 2/3` contains no non-zero integer (hence no rational)
  point: the square roots of three masses obeying Koide exactly are never commensurable. In
  particular no model with integer "charges" for `√m` can satisfy it exactly.
-/

namespace FHQM

open Real

theorem koideQ_threefold (a c θ : ℝ) (ha : a ≠ 0) :
    koideQ (a + c * cos θ) (a + c * cos (θ + 2 * π / 3)) (a + c * cos (θ + 4 * π / 3)) =
      (1 + c ^ 2 / (2 * a ^ 2)) / 3 := by
  have hr : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcs := sin_sq_add_cos_sq θ
  rw [cos_add, cos_add, cos_two_pi_div_three, sin_two_pi_div_three, cos_four_pi_div_three,
    sin_four_pi_div_three]
  have hsum : a + c * cos θ + (a + c * (cos θ * (-1 / 2) - sin θ * (√3 / 2))) +
      (a + c * (cos θ * (-1 / 2) - sin θ * -(√3 / 2))) = 3 * a := by ring
  have h9 : (3 * a) ^ 2 ≠ 0 := by positivity
  have ha2 : a ^ 2 ≠ 0 := by positivity
  have e : (1 + c ^ 2 / (2 * a ^ 2)) / 3 * (3 * a) ^ 2 = 3 * a ^ 2 + 3 * c ^ 2 / 2 := by
    field_simp
  rw [koideQ, hsum, div_eq_iff h9, e]
  linear_combination (c ^ 2 * sin θ ^ 2 / 2) * hr + (3 / 2 * c ^ 2) * hcs

theorem threefold_koide_iff (a c θ : ℝ) (ha : a ≠ 0) :
    koideQ (a + c * cos θ) (a + c * cos (θ + 2 * π / 3)) (a + c * cos (θ + 4 * π / 3)) = 2 / 3 ↔
      c ^ 2 = 2 * a ^ 2 := by
  have ha2 : a ^ 2 ≠ 0 := by positivity
  rw [koideQ_threefold a c θ ha]
  constructor
  · intro h
    have : c ^ 2 / (2 * a ^ 2) = 1 := by linarith
    rw [div_eq_one_iff_eq (by positivity)] at this
    exact this
  · intro h
    rw [h, div_self (by positivity)]
    norm_num

theorem cos_three_pi_div_four : cos (3 * π / 4) = -(√2 / 2) := by
  rw [show 3 * π / 4 = π - π / 4 by ring, cos_pi_sub, cos_pi_div_four]

/-- On the Koide circle the lightest mass vanishes exactly at `θ = π/12` (15°). -/
theorem koide_massless_point : 1 + √2 * cos (π / 12 + 2 * π / 3) = 0 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [show π / 12 + 2 * π / 3 = 3 * π / 4 by ring, cos_three_pi_div_four]
  linear_combination (-1 / 2 : ℝ) * h2

/-- For `0 ≤ θ < π/12` all three square roots of the masses are positive. -/
theorem koide_all_pos {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < π / 12) :
    0 < 1 + √2 * cos θ ∧ 0 < 1 + √2 * cos (θ + 2 * π / 3) ∧
      0 < 1 + √2 * cos (θ + 4 * π / 3) := by
  have hpi := pi_pos
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : 0 < (√2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hs2 : (√2 : ℝ) < 2 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    positivity
  · have hc : cos (3 * π / 4) < cos (θ + 2 * π / 3) :=
      cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
    rw [cos_three_pi_div_four] at hc
    nlinarith
  · have e : cos (θ + 4 * π / 3) = -cos (θ + π / 3) := by
      rw [show θ + 4 * π / 3 = θ + π / 3 + π by ring, cos_add_pi]
    have hc : cos (θ + π / 3) ≤ cos (π / 3) :=
      cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
    rw [cos_pi_div_three] at hc
    rw [e]
    nlinarith

theorem two_ninths_lt_pi_div_twelve : (2 : ℝ) / 9 < π / 12 := by
  have := pi_gt_three
  linarith

theorem sq_sum_mod_four : ∀ a b c : ZMod 4, a ^ 2 + b ^ 2 + c ^ 2 = 0 →
    2 * a = 0 ∧ 2 * b = 0 ∧ 2 * c = 0 := by decide

theorem even_of_two_mul_zmod {x : ℤ} (h : (2 * (x : ZMod 4)) = 0) : ∃ a, x = 2 * a := by
  have h' : ((2 * x : ℤ) : ZMod 4) = 0 := by push_cast; exact h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
  obtain ⟨k, hk⟩ := h'
  exact ⟨k, by push_cast at hk; omega⟩

theorem koide_all_even {x y z : ℤ} (h : 3 * (x ^ 2 + y ^ 2 + z ^ 2) = 2 * (x + y + z) ^ 2) :
    (∃ a, x = 2 * a) ∧ (∃ b, y = 2 * b) ∧ (∃ c, z = 2 * c) := by
  have h4 : x ^ 2 + y ^ 2 + z ^ 2 = 4 * (x * y + y * z + z * x) := by linear_combination h
  have hz : ((x : ZMod 4)) ^ 2 + (y : ZMod 4) ^ 2 + (z : ZMod 4) ^ 2 = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod 4) h4
    push_cast at this
    rw [this]
    have h40 : (4 : ZMod 4) = 0 := by decide
    rw [h40, zero_mul]
  obtain ⟨hx, hy, hz'⟩ := sq_sum_mod_four _ _ _ hz
  exact ⟨even_of_two_mul_zmod hx, even_of_two_mul_zmod hy, even_of_two_mul_zmod hz'⟩

theorem koide_no_integer_points_aux : ∀ (n : ℕ) (x y z : ℤ),
    x.natAbs + y.natAbs + z.natAbs = n → 3 * (x ^ 2 + y ^ 2 + z ^ 2) = 2 * (x + y + z) ^ 2 →
    x = 0 ∧ y = 0 ∧ z = 0
  | n, x, y, z, hn, h => by
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩⟩ := koide_all_even h
    by_cases h0 : n = 0
    · omega
    · have h' : 3 * (a ^ 2 + b ^ 2 + c ^ 2) = 2 * (a + b + c) ^ 2 := by linarith
      have hlt : a.natAbs + b.natAbs + c.natAbs < n := by omega
      obtain ⟨rfl, rfl, rfl⟩ :=
        koide_no_integer_points_aux (a.natAbs + b.natAbs + c.natAbs) a b c rfl h'
      simp
termination_by n => n

/-- The Koide cone `Q = 2/3` has no non-zero integer point. -/
theorem koide_no_integer_points (x y z : ℤ)
    (h : 3 * (x ^ 2 + y ^ 2 + z ^ 2) = 2 * (x + y + z) ^ 2) : x = 0 ∧ y = 0 ∧ z = 0 :=
  koide_no_integer_points_aux _ x y z rfl h

end FHQM
