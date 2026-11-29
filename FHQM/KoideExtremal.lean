/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.KoideUnitCell

/-!
# Koide's value as an extremum: maximal imaginarity, maximal discriminant

In `FHQM.KoideUnitCell` the value `|b|² = 1/2` of Koide's relation was singled out by an ad hoc
condition (a spin-½ weak value on the "spreading circle"), which an independent review showed to
be a reformulation. This file records a convention-free extremal characterization of the same
point.

Let `circ(1, b, b̄)` have non-negative eigenvalues `λ₀, λ₁, λ₂` (a Gram matrix of three states; the
`λ_k` are the `√m_k` in units of their mean).

* `imaginarity_max` uses the identity `6√3 · Im(b³) = (λ₂ − λ₁)(λ₀ − λ₁)(λ₀ − λ₂)`: the imaginary
  part of the loop amplitude `b³` (the third-order Bargmann invariant) is the product of the
  differences of the eigenvalues;
* `cubic_bound`, `discriminant_max`: for three non-negative numbers with sum `3` that product is
  at most `3√3/2`;
* `imaginarity_max`, `bargmann_im_max`: hence `Im(b³) ≤ 1/4`. That `1/4` is the largest imaginary
  part of a third-order Bargmann invariant is known (arXiv:2412.09070 and references there);
* `discriminant_max_eq`, `imaginarity_max_eq`: equality holds only for the triple
  `(0, (3 − √3)/2, (3 + √3)/2)`. Then `Σλ² = 6 = (2/3)(Σλ)²` — Koide's relation — and one eigenvalue
  vanishes: `|b|² = 1/2`, `Re(b³) = Im(b³) = 1/4`, flux `Φ = π/4`. This is the spin-½ triple along
  the axes of the cube (`spinEta_imaginarity`).

**Equivalent readings.** The squared product of differences is the volume of the unitary orbit of
a Hermitian matrix and the density of the Hilbert–Schmidt measure on the spectra of density
matrices. So the massless Koide triple is the spectrum of the `3 × 3` density matrix with the
largest unitary orbit — the most probable spectrum of a random density matrix.
* By Stieltjes' electrostatic argument the maximizers for `N` numbers are the zeros of the Laguerre
  polynomial `L_N^{(−1)}` (`laguerre_three_zeros` for `N = 3`; for `N ≤ 6` checked numerically in
  `scripts/koide_bridges.py`), and for them `Σx²/(Σx)² = 2/N` (`laguerre_mode_purity`): Koide's
  `2/3` for `N = 3` and Descartes' `1/2` — four mutually tangent circles, `FHQM.DescartesStar` — for
  `N = 4` (`descartes_from_laguerre`).
* The nonzero pair `3 ∓ √3` are the radial nodes of the hydrogen `3s` orbital
  (`hydrogen_3s_nodes`).

**The second distinguished point.** Without positivity the product of differences on the Koide
circle is largest at `Φ = π/2`, where the three numbers are equally spaced (`koide_equal_spacing`).
Brannen's formulas place the charged leptons and the neutrinos at the same distance `π/4 − 2/3`
before the two extrema `π/4` and `π/2` (`brannen_common_deficit`) — a restatement of his shift
`π/12`.

**What this does not give.** The extremum is Koide's value *together with a massless electron*
(`Φ = π/4`). The measured leptons keep Koide's value but have `Φ = 2/3`; they sit at
`√2 sin(2/3) ≈ 87.5 %` of the maximal discriminant (`lepton_imaginarity_below`). Nothing in this
file fixes `2/3`, and nothing explains why Koide's relation survives away from the extremum.
-/

namespace FHQM

open Complex ComplexConjugate

/-- For non-negative `a, c`: `6√3 · a c (c − a) ≤ (a + c)³`; the difference is
`(√3(c − a) − (a + c))² (√3(c − a) + 2(a + c))/2`. -/
theorem cubic_bound (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    6 * √3 * (a * c * (c - a)) ≤ (a + c) ^ 3 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : (0 : ℝ) < √3 := by positivity
  have h3le : (√3 : ℝ) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have key : (a + c) ^ 3 - 6 * √3 * (a * c * (c - a)) =
      (√3 * (c - a) - (a + c)) ^ 2 * (√3 * (c - a) + 2 * (a + c)) / 2 := by
    linear_combination (-(√3 * (c - a) ^ 3 / 2)) * h3
  have hpos : 0 ≤ √3 * (c - a) + 2 * (a + c) := by
    nlinarith [mul_nonneg hc h3p.le, mul_nonneg ha (sub_nonneg.2 h3le)]
  have := mul_nonneg (sq_nonneg (√3 * (c - a) - (a + c))) hpos
  linarith

/-- **Maximal discriminant.** For three non-negative numbers with sum `3` the product of their
differences is at most `3√3/2`. -/
theorem discriminant_max (p q r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hs : p + q + r = 3) : (q - p) * (r - p) * (r - q) ≤ 3 * √3 / 2 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : (0 : ℝ) < √3 := by positivity
  have step : ∀ a c : ℝ, 0 ≤ a → 0 ≤ c → a + c ≤ 3 → a * c * (c - a) ≤ 3 * √3 / 2 := by
    intro a c ha hc hac
    have hb := cubic_bound a c ha hc
    have h0 : 0 ≤ a + c := by linarith
    have hpow : (a + c) ^ 3 ≤ 27 := by
      have := pow_le_pow_left₀ h0 hac 3
      norm_num at this
      exact this
    by_contra h
    rw [not_le] at h
    nlinarith [mul_pos h3p (sub_pos.2 h)]
  rcases le_total p q with hpq | hpq
  · rcases le_total p r with hpr | hpr
    · have h := step (q - p) (r - p) (by linarith) (by linarith) (by linarith)
      have e : (q - p) * (r - p) * (r - q) = (q - p) * (r - p) * (r - p - (q - p)) := by ring
      rw [e]; exact h
    · have h := step (p - r) (q - r) (by linarith) (by linarith) (by linarith)
      have e : (q - p) * (r - p) * (r - q) = (p - r) * (q - r) * (q - r - (p - r)) := by ring
      rw [e]; exact h
  · rcases le_total q r with hqr | hqr
    · have h := step (r - q) (p - q) (by linarith) (by linarith) (by linarith)
      have e : (q - p) * (r - p) * (r - q) = (r - q) * (p - q) * (p - q - (r - q)) := by ring
      rw [e]; exact h
    · have h := step (p - r) (q - r) (by linarith) (by linarith) (by linarith)
      have e : (q - p) * (r - p) * (r - q) = (p - r) * (q - r) * (q - r - (p - r)) := by ring
      rw [e]; exact h

/-- **Maximal imaginarity.** For `b = x + iy` with non-negative eigenvalues `1 + 2x`, `1 − x ∓ √3 y`
of `circ(1, b, b̄)`: `Im(b³) = 3x²y − y³ ≤ 1/4`. The proof uses
`6√3 · Im(b³) = (λ₂ − λ₁)(λ₀ − λ₁)(λ₀ − λ₂)`: the imaginary part of the loop amplitude is the
product of the differences of the eigenvalues. -/
theorem imaginarity_max (x y : ℝ) (h0 : 0 ≤ 1 + 2 * x) (h1 : 0 ≤ 1 - x - √3 * y)
    (h2 : 0 ≤ 1 - x + √3 * y) : 3 * x ^ 2 * y - y ^ 3 ≤ 1 / 4 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : (0 : ℝ) < √3 := by positivity
  have hd := discriminant_max (1 - x - √3 * y) (1 - x + √3 * y) (1 + 2 * x) h1 h2 h0 (by ring)
  have e : ((1 - x + √3 * y) - (1 - x - √3 * y)) * ((1 + 2 * x) - (1 - x - √3 * y)) *
      ((1 + 2 * x) - (1 - x + √3 * y)) = 6 * √3 * (3 * x ^ 2 * y - y ^ 3) := by
    linear_combination (-(2 * √3 * y ^ 3)) * h3
  rw [e] at hd
  by_contra h
  rw [not_le] at h
  nlinarith [mul_pos h3p (sub_pos.2 h)]

/-- The same for the complex number `b`: the eigenvalues of `circ(1, b, b̄)` are
`1 + 2 Re(b ω^k)` (`circ_eigen`). -/
theorem bargmann_im_max (b : ℂ) (h0 : 0 ≤ 1 + 2 * b.re) (h1 : 0 ≤ 1 + 2 * (b * omega).re)
    (h2 : 0 ≤ 1 + 2 * (b * omega ^ 2).re) : (b ^ 3).im ≤ 1 / 4 := by
  have e1 : (b * omega).re = -(b.re / 2) - √3 / 2 * b.im := by
    simp [omega]; ring
  have e2 : (b * omega ^ 2).re = -(b.re / 2) + √3 / 2 * b.im := by
    rw [omega_sq_eq]; simp; ring
  have e3 : (b ^ 3).im = 3 * b.re ^ 2 * b.im - b.im ^ 3 := by
    simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
  rw [e1] at h1
  rw [e2] at h2
  rw [e3]
  exact imaginarity_max b.re b.im h0 (by linarith) (by linarith)

/-- Equality in `discriminant_max` forces Koide's relation `Σλ² = 6 = (2/3)(Σλ)²` and a vanishing
eigenvalue: the triple is `(0, (3 − √3)/2, (3 + √3)/2)` up to order. -/
theorem discriminant_max_eq (p q r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hs : p + q + r = 3) (he : (q - p) * (r - p) * (r - q) = 3 * √3 / 2) :
    p ^ 2 + q ^ 2 + r ^ 2 = 6 ∧ p * q * r = 0 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : (0 : ℝ) < √3 := by positivity
  have h3le : (√3 : ℝ) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h3lt : (√3 : ℝ) < 2 := by
    rcases h3le.lt_or_eq with h | h
    · exact h
    · rw [h] at h3; norm_num at h3
  have step : ∀ a c : ℝ, 0 ≤ a → 0 ≤ c → a + c ≤ 3 → a * c * (c - a) = 3 * √3 / 2 →
      a + c = 3 ∧ a ^ 2 + c ^ 2 = 6 := by
    intro a c ha hc hac hP
    have key : (a + c) ^ 3 - 6 * √3 * (a * c * (c - a)) =
        (√3 * (c - a) - (a + c)) ^ 2 * (√3 * (c - a) + 2 * (a + c)) / 2 := by
      linear_combination (-(√3 * (c - a) ^ 3 / 2)) * h3
    have hposw : 0 ≤ √3 * (c - a) + 2 * (a + c) := by
      nlinarith [mul_nonneg hc h3p.le, mul_nonneg ha (sub_nonneg.2 h3le)]
    have h27 : 6 * √3 * (a * c * (c - a)) = 27 := by
      rw [hP]; linear_combination (9 : ℝ) * h3
    have h0 : 0 ≤ a + c := by linarith
    have hge : 27 ≤ (a + c) ^ 3 := by
      have := mul_nonneg (sq_nonneg (√3 * (c - a) - (a + c))) hposw
      linarith
    have hsum : a + c = 3 := by
      by_contra hne
      have hlt : a + c < 3 := lt_of_le_of_ne hac hne
      have hq : 0 < 9 + 3 * (a + c) + (a + c) ^ 2 := by positivity
      have hpr := mul_pos (sub_pos.2 hlt) hq
      have e : (3 - (a + c)) * (9 + 3 * (a + c) + (a + c) ^ 2) = 27 - (a + c) ^ 3 := by ring
      linarith
    refine ⟨hsum, ?_⟩
    have hzero : (√3 * (c - a) - (a + c)) ^ 2 * (√3 * (c - a) + 2 * (a + c)) = 0 := by
      have h27' : (a + c) ^ 3 = 27 := by rw [hsum]; norm_num
      linarith
    have hposs : 0 < √3 * (c - a) + 2 * (a + c) := by
      nlinarith [mul_nonneg hc h3p.le, mul_nonneg ha (sub_nonneg.2 h3le)]
    have hsq : (√3 * (c - a) - (a + c)) ^ 2 = 0 := by
      rcases mul_eq_zero.1 hzero with h | h
      · exact h
      · exact absurd h hposs.ne'
    have hd : √3 * (c - a) = 3 := by
      have := pow_eq_zero_iff (two_ne_zero) |>.1 hsq
      linarith
    have h9 : (√3 * (c - a)) ^ 2 = 9 := by rw [hd]; norm_num
    rw [mul_pow, h3] at h9
    nlinarith
  rcases le_total p q with hpq | hpq
  · rcases le_total p r with hpr | hpr
    · have e : (q - p) * (r - p) * (r - p - (q - p)) = 3 * √3 / 2 := by rw [← he]; ring
      obtain ⟨h1, h2⟩ := step (q - p) (r - p) (by linarith) (by linarith) (by linarith) e
      have hp0 : p = 0 := by linarith
      subst hp0
      refine ⟨by nlinarith, by ring⟩
    · have e : (p - r) * (q - r) * (q - r - (p - r)) = 3 * √3 / 2 := by rw [← he]; ring
      obtain ⟨h1, h2⟩ := step (p - r) (q - r) (by linarith) (by linarith) (by linarith) e
      have hr0 : r = 0 := by linarith
      subst hr0
      refine ⟨by nlinarith, by ring⟩
  · rcases le_total q r with hqr | hqr
    · have e : (r - q) * (p - q) * (p - q - (r - q)) = 3 * √3 / 2 := by rw [← he]; ring
      obtain ⟨h1, h2⟩ := step (r - q) (p - q) (by linarith) (by linarith) (by linarith) e
      have hq0 : q = 0 := by linarith
      subst hq0
      refine ⟨by nlinarith, by ring⟩
    · have e : (p - r) * (q - r) * (q - r - (p - r)) = 3 * √3 / 2 := by rw [← he]; ring
      obtain ⟨h1, h2⟩ := step (p - r) (q - r) (by linarith) (by linarith) (by linarith) e
      have hr0 : r = 0 := by linarith
      subst hr0
      refine ⟨by nlinarith, by ring⟩

/-- Equality in `imaginarity_max` holds only at Koide's modulus `|b|² = 1/2` with
`Re(b³) = Im(b³) = 1/4`, i.e. flux `Φ = π/4`: the massless point. -/
theorem imaginarity_max_eq (x y : ℝ) (h0 : 0 ≤ 1 + 2 * x) (h1 : 0 ≤ 1 - x - √3 * y)
    (h2 : 0 ≤ 1 - x + √3 * y) (he : 3 * x ^ 2 * y - y ^ 3 = 1 / 4) :
    x ^ 2 + y ^ 2 = 1 / 2 ∧ x ^ 3 - 3 * x * y ^ 2 = 1 / 4 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e : ((1 - x + √3 * y) - (1 - x - √3 * y)) * ((1 + 2 * x) - (1 - x - √3 * y)) *
      ((1 + 2 * x) - (1 - x + √3 * y)) = 3 * √3 / 2 := by
    linear_combination (-(2 * √3 * y ^ 3)) * h3 + (6 * √3) * he
  obtain ⟨hs, hpr⟩ := discriminant_max_eq (1 - x - √3 * y) (1 - x + √3 * y) (1 + 2 * x) h1 h2 h0
    (by ring) e
  have hn : x ^ 2 + y ^ 2 = 1 / 2 := by
    have : (1 - x - √3 * y) ^ 2 + (1 - x + √3 * y) ^ 2 + (1 + 2 * x) ^ 2 =
        3 + 6 * x ^ 2 + 6 * y ^ 2 := by
      linear_combination (2 * y ^ 2) * h3
    linarith
  refine ⟨hn, ?_⟩
  have hdet : (1 - x - √3 * y) * (1 - x + √3 * y) * (1 + 2 * x) =
      1 - 3 * (x ^ 2 + y ^ 2) + 2 * (x ^ 3 - 3 * x * y ^ 2) := by
    linear_combination (-(y ^ 2 * (1 + 2 * x))) * h3
  rw [hdet, hn] at hpr
  linarith

/-- The spin-½ triple along the axes of the cube attains the maximum. -/
theorem spinEta_imaginarity : (spinEta ^ 3).im = 1 / 4 := by
  rw [spinEta_cube]

/-- The measured leptons (same modulus, flux `2/3`) are strictly below the maximum:
`Im(b³) = (√2/4) sin(2/3)`, which is `√2 sin(2/3) ≈ 87.5 %` of `1/4`. -/
theorem lepton_imaginarity_below : √2 / 4 * Real.sin (2 / 3) < 1 / 4 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2p : (0 : ℝ) < √2 := by positivity
  have hlt : Real.sin (2 / 3) < Real.sin (Real.pi / 4) := by
    apply Real.sin_lt_sin_of_lt_of_le_pi_div_two
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
    · linarith [Real.pi_gt_three]
  rw [Real.sin_pi_div_four] at hlt
  nlinarith

/-- The maximizing triple is half of `(0, 3 − √3, 3 + √3)`, the zeros of `x (x² − 6x + 6)`, which is
`−6 L₃^{(−1)}(x)`; `x² − 6x + 6 = 2 L₂^{(1)}(x)`. -/
theorem laguerre_three_zeros :
    (3 - √3) ^ 2 - 6 * (3 - √3) + 6 = 0 ∧ (3 + √3) ^ 2 - 6 * (3 + √3) + 6 = 0 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor <;> linear_combination h3

/-- The zeros of the Laguerre polynomial `L_N^{(−1)}` have `Σx = N(N−1)` and
`Σ_{i<j} x_i x_j = N(N−1)²(N−2)/2` (Vieta), hence `Σx²/(Σx)² = 2/N`: Koide's `2/3` for `N = 3`,
Descartes' `1/2` for `N = 4`. -/
theorem laguerre_mode_purity (N : ℝ) :
    N * ((N * (N - 1)) ^ 2 - 2 * (N * (N - 1) ^ 2 * (N - 2) / 2)) = 2 * (N * (N - 1)) ^ 2 := by
  ring

/-- `N = 4`: zero together with the three zeros of `x³ − 12x² + 36x − 24 = −6 L₃^{(1)}(x)` satisfies
Descartes' relation `2 Σk² = (Σk)²` (four mutually tangent circles, one of them a straight line). -/
theorem descartes_from_laguerre (u v w : ℝ) (h1 : u + v + w = 12)
    (h2 : u * v + v * w + w * u = 36) :
    2 * (0 ^ 2 + u ^ 2 + v ^ 2 + w ^ 2) = (0 + u + v + w) ^ 2 := by
  have e : u ^ 2 + v ^ 2 + w ^ 2 = (u + v + w) ^ 2 - 2 * (u * v + v * w + w * u) := by ring
  rw [show (0 : ℝ) ^ 2 + u ^ 2 + v ^ 2 + w ^ 2 = u ^ 2 + v ^ 2 + w ^ 2 by ring, e, h1, h2]
  rw [show (0 : ℝ) + u + v + w = u + v + w by ring, h1]
  norm_num

/-- The radial function of the hydrogen `3s` state is `(27 − 18ρ + 2ρ²) e^{-ρ/3}` (`ρ = r/a₀`, from
memory): its nodes are `(3/2)(3 ∓ √3)`, in the ratio `2 + √3` of the massless Koide triple. -/
theorem hydrogen_3s_nodes :
    2 * (3 / 2 * (3 - √3)) ^ 2 - 18 * (3 / 2 * (3 - √3)) + 27 = 0 ∧
      2 * (3 / 2 * (3 + √3)) ^ 2 - 18 * (3 / 2 * (3 + √3)) + 27 = 0 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor <;> linear_combination (9 / 2 : ℝ) * h3

/-! ## The second distinguished point of the Koide circle: equal spacing -/

/-- Without the positivity constraint the product of differences on the Koide circle is largest at
the flux `Φ = π/2` (`δ = π/6`): the three numbers are equally spaced, `1 − √(3/2)`, `1`,
`1 + √(3/2)` (the zeros of the Hermite polynomial `H₃`, shifted), and one of them is negative. -/
theorem koide_equal_spacing :
    1 + √2 * Real.cos (Real.pi / 6) = 1 + √2 * √3 / 2 ∧
      1 + √2 * Real.cos (Real.pi / 6 + 2 * Real.pi / 3) = 1 - √2 * √3 / 2 ∧
      1 + √2 * Real.cos (Real.pi / 6 + 4 * Real.pi / 3) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.cos_pi_div_six]; ring
  · rw [show Real.pi / 6 + 2 * Real.pi / 3 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_six]
    ring
  · rw [show Real.pi / 6 + 4 * Real.pi / 3 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two]
    ring

/-- Brannen's two formulas in this language: the charged leptons (`Φ = 2/3`) stop short of the
positive extremum `π/4`, and the neutrinos (`Φ = 2/3 + π/4`) stop short of the unconstrained
extremum `π/2`, by the same amount `π/4 − 2/3`. A restatement of the shift `π/12`, not evidence. -/
theorem brannen_common_deficit :
    Real.pi / 2 - (2 / 3 + Real.pi / 4) = Real.pi / 4 - 2 / 3 := by ring

end FHQM
