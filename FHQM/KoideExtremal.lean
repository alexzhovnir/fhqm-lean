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

**The unit cell.** The two parameters of `FHQM.KoideUnitCell` that are set to one are a single
geometric condition: the parabola of a leg passes through the two turning points of the zero-point
circle `q² + k² = 1` of the Gaussian (`leg_trajectory`, `leg_inscribed_iff`, `leg_inside_circle`).
In that quadrant the area under the parabola is `2/3`, the lepton flux, and the area under the
circle is `π/4`, the flux of the extremum (`cell_area_parabola`, `cell_area_circle`, `cell_lune`).
Brannen's neutrino flux `2/3 + π/4` is the sum of the two. This states the two unexplained units
as one picture; it does not explain why the path is a parabola.

**Why radians.** Quantization and topology measure areas in units of `h = 2πħ` and give roots of
unity; the lepton flux is a rational area in units of `ħ`. A non-zero rational number of radians
is never a root-of-unity angle (`rational_radian_infinite_order`, from the irrationality of `π`),
so the lepton twist has infinite order (`lepton_twist_infinite_order`) and the unit cell is
incommensurate with the Planck cell (`unit_cell_not_commensurate`).

**One qubit, any angle.** Brannen's formula itself is a statement about one spin ½: the three
generations are a trine (three coplanar directions at 120°), and `√m_k / Σ√m` are the weak values
of the trine measurement between a pre-selected and a post-selected state in the same plane
(`trine_weak_value`, `trine_weak_sum`, `brannen_weak_value`, `koide_product_form`). Koide's
relation holds iff those two states are unbiased, `|⟨A|B⟩|² = 1/2`, for every orientation `δ` of
the trine (`weak_koide_iff`): here Koide's value does survive away from the extremum. A massless
electron is an orthogonality (`band_zero`); the negative root of Brannen's neutrino formula is an
anomalous (negative) weak value (`neutrino_root_negative`). The angle `δ` is the orientation of the
trine relative to the bisector of the two states and remains free.
In generation space the same statement reads: `√m_k ∝ A_k B_k`, the entrywise product of two unit
vectors orthogonal to `(1, 1, 1)`, and Koide's relation holds iff they make 45°
(`cartan_product`); at the massless point one of them is the root direction `(1, 0, −1)/√2`
(`massless_cartan_pair`, `spin_one_zeeman_koide`), and for the measured leptons it is `1.13°` away
from it.

**The Lobachevsky plane of packet shapes.** The free factor of a leg is a statement of hyperbolic
geometry: the shapes of Gaussian packets form the upper half-plane, free spreading is a horocyclic
motion, `k₀ = sinh(d/2)`, the modulus is `1/cosh(d/2)` and the spreading phase is the Gudermannian
of `d/2` (`leg_modulus_lobachevsky`, `shear_half_distance`). Koide's value is `sinh(d/2) = 1`:
Lobachevsky's angle of parallelism equals 45° (`koide_gudermannian`, `koide_distance`). The
convention-free geometric phase of one leg is the area under the parabola in the phase plane plus
a quarter of the area of the horocyclic segment, `(2/3)k₀³ + (k₀ − arctan k₀)/2` (numerical,
`scripts/koide_bridges.py`).

**One closed cycle.** If after a leg the packet is given back its shape (evolution under `−k²`),
the whole process is the identity times `e^{-i k₀³/3}` on every state (`leg_cycle`), and for every
state centred at the origin its geometric phase is `(2/3) k₀³` (`leg_cycle_geometric`; numerical
check for non-Gaussian states in the script). So the lepton flux can be stated without a Gaussian,
without two legs, without the spreading phase and without a zero of energy: it is the geometric
phase `(2/3)Λ` of one cycle with `Λ = k₀³`, and the data give `Λ = 1.00001(3)`.

**What this does not give.** The extremum is Koide's value *together with a massless electron*
(`Φ = π/4`). The measured leptons keep Koide's value but have `Φ = 2/3`; they sit at
`√2 sin(2/3) ≈ 87.5 %` of the maximal discriminant (`lepton_imaginarity_below`). Nothing in this
file fixes `2/3`, and nothing explains why Koide's relation survives away from the extremum.
-/

namespace FHQM

open Complex ComplexConjugate MeasureTheory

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

/-! ## The unit cell as one geometric condition: circle against parabola -/

/-- A leg with boost `k₀` under `H = k² + f q`: `k(t) = k₀ − f t`, `q(t) = 2 k₀ t − f t²`. Eliminating
the time gives the parabola `f q = k₀² − k²` in the plane (coordinate, momentum). -/
theorem leg_trajectory (k₀ f t : ℝ) :
    f * (2 * k₀ * t - f * t ^ 2) = k₀ ^ 2 - (k₀ - f * t) ^ 2 := by ring

/-- **Both units from one condition.** The Gaussian `e^{-k²/2}` is the ground state of the
oscillator `(k² + q²)/2`; its classical orbit is the circle `q² + k² = 1` with turning points
`(q, k) = (0, 1)` and `(1, 0)`. The parabola of a leg passes through these two points iff
`k₀ = 1` and `f = 1`. -/
theorem leg_inscribed_iff (k₀ f : ℝ) (hk : 0 < k₀) :
    (f * 0 = k₀ ^ 2 - 1 ^ 2 ∧ f * 1 = k₀ ^ 2 - 0 ^ 2) ↔ (k₀ = 1 ∧ f = 1) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hk1 : k₀ = 1 := by nlinarith
    refine ⟨hk1, ?_⟩
    rw [hk1] at h2
    linarith
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- The inscribed parabola `q = 1 − k²` lies inside the zero-point circle on the quadrant. -/
theorem leg_inside_circle (k : ℝ) (h0 : 0 ≤ k) (h1 : k ≤ 1) : (1 - k ^ 2) ^ 2 + k ^ 2 ≤ 1 := by
  nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1), sq_nonneg k]

/-- Area of the quadrant under the parabola: `2/3` — the lepton flux (Archimedes). -/
theorem cell_area_parabola : ∫ k in (0 : ℝ)..1, (1 - k ^ 2) = 2 / 3 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun k : ℝ => k - k ^ 3 / 3) (1 - x ^ 2) x := by
    intro x _
    have h := (hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 3)
    convert h using 1
    norm_num
  have hint : IntervalIntegrable (fun k : ℝ => 1 - k ^ 2) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

/-- Area of the quadrant of the circle: `π/4` — the flux of the extremal (massless) point. -/
theorem cell_area_circle : ∫ k in (0 : ℝ)..1, √(1 - k ^ 2) = Real.pi / 4 := by
  have hfull : ∫ x in (-1 : ℝ)..1, √(1 - x ^ 2) = Real.pi / 2 := integral_sqrt_one_sub_sq
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => √(1 - x ^ 2)) volume a b := by
    intro a b
    apply Continuous.intervalIntegrable
    fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint (-1) 0) (hint 0 1)
  have hneg : ∫ x in (-1 : ℝ)..0, √(1 - x ^ 2) = ∫ x in (0 : ℝ)..1, √(1 - x ^ 2) := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) (fun x : ℝ => √(1 - x ^ 2))
    simp only [neg_sq, neg_zero] at h
    rw [h]
  rw [hneg, hfull] at hsplit
  linarith

/-- The lune between the circle and the parabola: `π/4 − 2/3`, the amount by which the leptons stop
short of the extremum. -/
theorem cell_lune :
    (∫ k in (0 : ℝ)..1, √(1 - k ^ 2)) - ∫ k in (0 : ℝ)..1, (1 - k ^ 2) = Real.pi / 4 - 2 / 3 := by
  rw [cell_area_circle, cell_area_parabola]

/-! ## Why radians: areas in units of `ħ`, not of `h` -/

/-- A non-zero rational number of radians is never the angle of a root of unity: `e^{i r n} ≠ 1`
for every `n ≥ 1`, because `π` is irrational. -/
theorem rational_radian_infinite_order (r : ℚ) (hr : r ≠ 0) (n : ℕ) (hn : 0 < n) :
    Complex.exp (I * (((r : ℝ) * (n : ℝ) : ℝ) : ℂ)) ≠ 1 := by
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨m, hm⟩ := h
  have hreal : (r : ℝ) * n = m * (2 * Real.pi) := by
    have := congrArg Complex.im hm
    simpa using this
  have hrn : (r : ℝ) * n ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hr) (by exact_mod_cast hn.ne')
  have hm0 : (m : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hreal
    exact hrn hreal
  have hpi : Real.pi = ((r * n / (2 * m) : ℚ) : ℝ) := by
    push_cast
    rw [eq_div_iff (mul_ne_zero two_ne_zero hm0)]
    linarith
  exact irrational_pi ⟨_, hpi.symm⟩

/-- The lepton twist: a shift operator `T` with `T³ = e^{2i/3}` (`twist_cube`) has infinite order —
no power of `e^{2i/3}` is `1`. No finite symmetry group can produce the lepton flux. -/
theorem lepton_twist_infinite_order (n : ℕ) (hn : 0 < n) :
    Complex.exp (I * (((2 / 3 : ℝ) * (n : ℝ) : ℝ) : ℂ)) ≠ 1 := by
  have h := rational_radian_infinite_order (2 / 3) (by norm_num) n hn
  simpa using h

/-- A cell of area `ħ` is incommensurate with the Planck cell `h = 2πħ`: two displacements spanning
the unit cell commute up to the phase `e^{i}`, i.e. they generate the irrational rotation algebra
with parameter `1/2π`. -/
theorem unit_cell_not_commensurate : Irrational (1 / (2 * Real.pi)) := by
  have h : Irrational (2 * Real.pi) := by
    have := irrational_pi.natCast_mul (m := 2) (by norm_num)
    simpa using this
  simpa [one_div] using h.inv

/-! ## One qubit: the roots of the masses as weak values of the trine -/

/-- Brannen's form with a general amplitude `r = 1/cos φ₀` as a product of two cosines. -/
theorem brannen_weak_value (θ φ₀ : ℝ) (h : Real.cos φ₀ ≠ 0) :
    1 + Real.cos θ / Real.cos φ₀ =
      2 * Real.cos ((θ + φ₀) / 2) * Real.cos ((θ - φ₀) / 2) / Real.cos φ₀ := by
  have e := Real.cos_add_cos θ φ₀
  rw [← e]
  field_simp
  ring

/-- Koide's amplitude `√2 = 1/cos(π/4)`: `1 + √2 cos θ = 2√2 cos(π/8 + θ/2) cos(π/8 − θ/2)`. -/
theorem koide_product_form (θ : ℝ) :
    1 + √2 * Real.cos θ =
      2 * √2 * Real.cos (Real.pi / 8 + θ / 2) * Real.cos (Real.pi / 8 - θ / 2) := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have e := Real.cos_add_cos θ (Real.pi / 4)
  rw [Real.cos_pi_div_four] at e
  have e1 : (θ + Real.pi / 4) / 2 = Real.pi / 8 + θ / 2 := by ring
  have e2 : Real.cos ((θ - Real.pi / 4) / 2) = Real.cos (Real.pi / 8 - θ / 2) := by
    rw [← Real.cos_neg]; congr 1; ring
  rw [e1, e2] at e
  linear_combination (√2) * e - (1 / 2 : ℝ) * h2

/-- **The roots of the masses as weak values.** For planar spin-½ kets `(cos(φ/2), sin(φ/2))` — a
pre-selected state `B` at angle `+φ₀`, a post-selected state `A` at `−φ₀`, and a generation state
at angle `θ` — the weak value of the generation projector, `⟨A|k⟩⟨k|B⟩/⟨A|B⟩`, is
`(1 + cos θ / cos φ₀)/2`. With the three generation states at `θ_k = δ + 2πk/3` (a trine) this is
Brannen's formula with `r = 1/cos φ₀`, for every `δ`. -/
theorem trine_weak_value (θ φ₀ : ℝ) (h : Real.cos φ₀ ≠ 0) :
    (Real.cos (-φ₀ / 2) * Real.cos (θ / 2) + Real.sin (-φ₀ / 2) * Real.sin (θ / 2)) *
        (Real.cos (θ / 2) * Real.cos (φ₀ / 2) + Real.sin (θ / 2) * Real.sin (φ₀ / 2)) /
      (Real.cos (-φ₀ / 2) * Real.cos (φ₀ / 2) + Real.sin (-φ₀ / 2) * Real.sin (φ₀ / 2)) =
      (1 + Real.cos θ / Real.cos φ₀) / 2 := by
  have i1 : Real.cos (-φ₀ / 2) * Real.cos (θ / 2) + Real.sin (-φ₀ / 2) * Real.sin (θ / 2) =
      Real.cos ((θ + φ₀) / 2) := by
    rw [← Real.cos_sub]; rw [← Real.cos_neg]; congr 1; ring
  have i2 : Real.cos (θ / 2) * Real.cos (φ₀ / 2) + Real.sin (θ / 2) * Real.sin (φ₀ / 2) =
      Real.cos ((θ - φ₀) / 2) := by
    rw [← Real.cos_sub]; congr 1; ring
  have i3 : Real.cos (-φ₀ / 2) * Real.cos (φ₀ / 2) + Real.sin (-φ₀ / 2) * Real.sin (φ₀ / 2) =
      Real.cos φ₀ := by
    rw [← Real.cos_sub]; rw [← Real.cos_neg]; congr 1; ring
  rw [i1, i2, i3, brannen_weak_value θ φ₀ h]
  ring

/-- Koide's relation holds iff the pre- and post-selected states are unbiased:
`(1 + r²/2)/3 = 2/3` with `r = 1/c`, `c = ⟨A|B⟩`, iff `|⟨A|B⟩|² = 1/2` — whatever the orientation
`δ` of the trine. -/
theorem weak_koide_iff (c : ℝ) (hc : c ≠ 0) : (1 + (1 / c) ^ 2 / 2) / 3 = 2 / 3 ↔ c ^ 2 = 1 / 2 := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  constructor
  · intro e
    have e1 : (1 / c) ^ 2 = 2 := by linarith
    rw [one_div, inv_pow] at e1
    have : c ^ 2 * (c ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hc2
    rw [e1] at this
    linarith
  · intro e
    rw [one_div, inv_pow, e]
    norm_num

/-- The three weak values of the trine measurement `{(2/3)|k⟩⟨k|}` add up to one: they are
quasi-probabilities, equal to `√m_k / Σ√m`. -/
theorem trine_weak_sum (θ φ₀ : ℝ) :
    (1 + Real.cos θ / Real.cos φ₀) / 3 + (1 + Real.cos (θ + 2 * Real.pi / 3) / Real.cos φ₀) / 3 +
      (1 + Real.cos (θ + 4 * Real.pi / 3) / Real.cos φ₀) / 3 = 1 := by
  have h := design_sum θ
  have e : Real.cos θ / Real.cos φ₀ + Real.cos (θ + 2 * Real.pi / 3) / Real.cos φ₀ +
      Real.cos (θ + 4 * Real.pi / 3) / Real.cos φ₀ = 0 := by
    rw [← add_div, ← add_div, h, zero_div]
  linarith

/-! ## The same in generation space: an entrywise product of two vectors at 45° -/

/-- **The roots of the masses as an entrywise product.** A unit vector of the plane `x + y + z = 0`
has components `√(2/3) cos(α + 2πk/3)`. The product of the components of two such vectors is
`[cos(α − β) + cos(α + β + 4πk/3)]/3` (apply this with `α + 2πk/3`, `β + 2πk/3`): Brannen's form
with `r = 1/cos(α − β)`. Koide's relation holds iff the two vectors make 45° (`weak_koide_iff`). -/
theorem cartan_product (α β : ℝ) :
    (√(2 / 3) * Real.cos α) * (√(2 / 3) * Real.cos β) =
      (Real.cos (α - β) + Real.cos (α + β)) / 3 := by
  have h : (√(2 / 3) : ℝ) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  rw [Real.cos_sub, Real.cos_add]
  linear_combination (Real.cos α * Real.cos β) * h

/-- The massless point in this form (order `τ, e, μ`): `B = (1, 0, −1)/√2` — a root direction of
`SU(3)`, with no electron component — and `A = ((3+√3)/6, −1/√3, −(3−√3)/6)`: both of zero sum, of
unit length, at 45°. -/
theorem massless_cartan_pair :
    ((3 + √3) / 6 + -(1 / √3) + -((3 - √3) / 6) = 0) ∧
      (((3 + √3) / 6) ^ 2 + (1 / √3) ^ 2 + ((3 - √3) / 6) ^ 2 = 1) ∧
      ((3 + √3) / 6 * (1 / √2) + -(1 / √3) * 0 + -((3 - √3) / 6) * -(1 / √2) = √2 / 2) := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3p : (√3 : ℝ) ≠ 0 := by positivity
  have h2p : (√2 : ℝ) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linear_combination (2 : ℝ) * h3
  · field_simp
    linear_combination (2 * √3 ^ 2 - 12 : ℝ) * h3
  · field_simp
    linear_combination (-6 * √3 : ℝ) * h2

/-- The same point for a spin-1 triplet `(τ, e, μ) = (+1, 0, −1)`: the levels of `J_z² + J_z/√3`
(quadratic plus linear Zeeman term), `1 + 1/√3`, `0`, `1 − 1/√3`, satisfy Koide's relation. -/
theorem spin_one_zeeman_koide :
    ((1 + 1 / √3) ^ 2 + 0 ^ 2 + (1 - 1 / √3) ^ 2) / ((1 + 1 / √3) + 0 + (1 - 1 / √3)) ^ 2 = 2 / 3 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : (√3 : ℝ) ≠ 0 := by positivity
  field_simp
  linear_combination (-2 : ℝ) * h3

/-! ## The Lobachevsky plane of packet shapes -/

/-- Gaussian packets of all widths and chirps form the Lobachevsky (upper half) plane; free
spreading moves the shape along a horocycle, and the boost of the leg is `k₀ = sinh(d/2)`, where
`d` is the Lobachevsky distance between the initial and the final shape. The two-leg modulus
squared `1/(1 + k₀²)` is `1/cosh²(d/2)`. -/
theorem leg_modulus_lobachevsky (x : ℝ) : 1 / (1 + Real.sinh x ^ 2) = 1 / Real.cosh x ^ 2 := by
  rw [Real.cosh_sq]
  ring_nf

/-- For the shear by `2k₀` along the horocycle `Im τ = 1` (`cosh d = 1 + 2k₀²`): `cosh²(d/2) = 1 + k₀²`. -/
theorem shear_half_distance (k₀ x : ℝ) (h : Real.cosh (2 * x) = 1 + 2 * k₀ ^ 2) :
    Real.cosh x ^ 2 = 1 + k₀ ^ 2 := by
  have h1 := Real.cosh_two_mul x
  have h2 := Real.cosh_sq x
  nlinarith

/-- Koide's value in this plane: `sinh(d/2) = 1`. Then the modulus squared is `1/2` and the
spreading phase — the Gudermannian of `d/2`, the complement of Lobachevsky's angle of parallelism —
is `π/4`: the angle of parallelism is exactly 45°. -/
theorem koide_gudermannian (x : ℝ) (h : Real.sinh x = 1) :
    1 / Real.cosh x ^ 2 = 1 / 2 ∧ Real.arctan (Real.sinh x) = Real.pi / 4 := by
  refine ⟨?_, ?_⟩
  · rw [← leg_modulus_lobachevsky, h]; norm_num
  · rw [h, Real.arctan_one]

/-- … and half the distance is `arsinh 1 = ln(1 + √2)`, the logarithm of the silver ratio. -/
theorem koide_distance : Real.arsinh 1 = Real.log (1 + √2) := by
  simp [Real.arsinh]
  norm_num

/-! ## One closed cycle -/

/-- **One closed cycle.** Boost by `k₀`, evolve under `k² + q` for the time `k₀`, translate back by
`k₀²`, then evolve under `−k²` for the time `k₀` (multiplication by `e^{i k₀ k²}`): the composite is
the identity times the number `e^{-i k₀³/3}`, on every state. -/
theorem leg_cycle (ψ : ℝ → ℂ) (k k₀ : ℝ) :
    Complex.exp (I * (k₀ * (k : ℂ) ^ 2)) * legShift (k₀ ^ 2) (legEvolve k₀ (legBoost k₀ ψ)) k =
      Complex.exp (-(I * (k₀ ^ 3 / 3))) * ψ k := by
  rw [leg_operator, ← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- The geometric (Aharonov–Anandan) phase of that cycle for a state centred at the origin with
`⟨k²⟩ = m₂`: total phase `−k₀³/3` plus `∫⟨H⟩ dt = (m₂ + k₀²) k₀ − m₂ k₀`. It is `(2/3) k₀³`, the
area under the parabola, whatever the state and whatever the zero of energy. -/
theorem leg_cycle_geometric (k₀ m2 : ℝ) :
    -(k₀ ^ 3 / 3) + ((m2 + k₀ ^ 2) * k₀ - m2 * k₀) = 2 / 3 * k₀ ^ 3 := by ring

end FHQM
