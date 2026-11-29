/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.KoideGenerations

/-!
# One exact amplitude: the unit cell of a particle in a uniform field

A model with no free dimensionless parameter. Take the canonical pair `[q, k] = i` in which the
Hamiltonian of a particle in a uniform field is `H = k² + q`, and the symmetric Gaussian vacuum
`ψ₀(k) = π^{-1/4} e^{-k²/2}` of that pair. One *leg* is: boost the momentum by `k₀`, let the state
evolve until the turning point (time `k₀`), translate it back by the distance travelled (`k₀²`).
The amplitude to find the vacuum again is the Gaussian integral

`𝒜₁(k₀) = π^{-1/2} ∫ e^{-k²} e^{-i (k₀ k² + k₀³/3)} dk = (1 + i k₀)^{-1/2} · e^{-i k₀³/3}`

(`leg_amplitude`; the reduction of the three operations to this integral is
`leg_is_free_times_phase`: a leg is free evolution for the time `k₀` times the number
`e^{-i k₀³/3}`; it is also checked numerically in `scripts/koide_bridges.py`). Its square, the amplitude of two independent
legs, is `(1 + i k₀)^{-1} e^{-2i k₀³/3}`:

* `leg_sq_modulus`: the modulus squared is `1/(1 + k₀²)` — the spreading of a wave packet;
* `leg_koide_iff`: it equals Koide's `1/2` iff `k₀² = 1`: the boost is the unit of the canonical
  pair (the momentum amplitude of the vacuum itself), the leg lasts one spreading time;
* `leg_sq_unit`: at `k₀ = 1` the squared amplitude is exactly `e^{-i(2/3 + π/4)}/√2`: Koide's
  `1/√2` and the flux `2/3 + π/4` of Brannen's neutrino formula;
* `leg_sq_unit_charged`: without the phase `π/4` of the free spreading it is `e^{-2i/3}/√2`, the
  number of the charged leptons.

**Why the unit.** The same loop number can be read as the weak value of one generation's
projector between the other two (`weak_value_loop`). For spin ½ along the axes of the cube it is
`1/(1 + i)` (`cube_weak_value`); the spreading factor `1/(1 + ik)` lies on the circle `|W|² = Re W`
(`spreading_circle`); and a number that is both — on that circle and with vanishing Gram
determinant (three kets in two dimensions) — is `|W|² = 1/2` or the trivial `1`
(`spin_spread_unique`, `cube_on_both`; in terms of the states themselves: `gram_det_weak`,
`koide_from_spin_and_spread`). So Koide's value and the unit boost are the only point
where the spin-½ reading and the wave-packet reading agree. In the language of the spin alone
(`quadrature_iff`): the perpendicular axes are the only three-fold symmetric ones for which the
path through the third state and the path through its complement are a quarter-turn out of phase.

**Dirac against Majorana — a reading, not a derivation.** Two identical legs keep the factor
`1/(1 + i) = e^{-iπ/4}/√2` (`free_majorana`): `2/3 + π/4`, the neutrino number. The charged-lepton
number is the same without `π/4`; it is obtained if one of the two legs carries the opposite
geometric phase (`free_dirac`) while the phase of the field is unchanged — as for a Dirac mass
built from a field and the conjugate of its partner. This last step is assumed: in the wave-packet
picture the opposite spreading phase means reversed time, which would reverse the phase of the
field as well.

So in this model the two numbers of the spectrum are not independent: the modulus and the phase are
functions of the one quantity `k₀`, and Koide's value of the modulus forces the phase
(`leg_phase_of_koide`: `(2/3) k₀³ = 2/3`). What is assumed: the uniform field, the canonical
vacuum, and that the loop number of the mass matrix is the squared leg amplitude. The lepton data
give `k₀ = 1.000007(15)` from the modulus and `1.000004(9)` from the phase.
-/

namespace FHQM

open Complex ComplexConjugate MeasureTheory

/-- The amplitude of one leg as a Gaussian integral (not yet divided by `√π`). -/
theorem leg_amplitude (T : ℝ) :
    ∫ k : ℝ, Complex.exp (-(k : ℂ) ^ 2) * Complex.exp (-(I * (T * (k : ℂ) ^ 2 + T ^ 3 / 3))) =
      Complex.exp (-(I * (T ^ 3 / 3))) * ((Real.pi : ℂ) / (1 + I * T)) ^ (1 / 2 : ℂ) := by
  have hb : 0 < ((1 : ℂ) + I * T).re := by simp
  have h := integral_gaussian_complex hb
  have e : ∀ k : ℝ, Complex.exp (-(k : ℂ) ^ 2) *
      Complex.exp (-(I * (T * (k : ℂ) ^ 2 + T ^ 3 / 3))) =
      Complex.exp (-(I * (T ^ 3 / 3))) * Complex.exp (-((1 : ℂ) + I * T) * (k : ℂ) ^ 2) := by
    intro k
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  simp_rw [e]
  rw [integral_const_mul, h]

/-- **One leg is free motion times a number.** In the momentum representation the three operations
of a leg multiply the wave function by `exp(-i[((k + k₀)³ − k³)/3 − k k₀²])`; this exponent is
`k₀ k² + k₀³/3`: free evolution for the time `k₀` and the constant `k₀³/3`. A uniform force is
equivalent to an accelerated frame, and all it contributes is the number `e^{-i k₀³/3}`. -/
theorem leg_is_free_times_phase (k k₀ : ℝ) :
    ((k + k₀) ^ 3 - k ^ 3) / 3 - k * k₀ ^ 2 = k₀ * k ^ 2 + k₀ ^ 3 / 3 := by ring

/-- `(1 + i k₀)⁻¹` in components. -/
theorem inv_one_add_I_mul (k₀ : ℝ) :
    ((1 : ℂ) + I * k₀)⁻¹ = ⟨1 / (1 + k₀ ^ 2), -(k₀ / (1 + k₀ ^ 2))⟩ := by
  have hpos : (1 : ℝ) + k₀ ^ 2 ≠ 0 := by positivity
  apply inv_eq_of_mul_eq_one_right
  apply Complex.ext <;> simp <;> field_simp
  ring

/-- Modulus squared of the squared leg amplitude: the spreading factor `1/(1 + k₀²)`. -/
theorem leg_sq_modulus (k₀ : ℝ) : Complex.normSq (((1 : ℂ) + I * k₀)⁻¹) = 1 / (1 + k₀ ^ 2) := by
  have hpos : (1 : ℝ) + k₀ ^ 2 ≠ 0 := by positivity
  rw [inv_one_add_I_mul, Complex.normSq_mk]
  field_simp

/-- Koide's value `|b|²/a² = 1/2` holds iff the boost is the unit of the canonical pair. -/
theorem leg_koide_iff (k₀ : ℝ) : (1 : ℝ) / (1 + k₀ ^ 2) = 1 / 2 ↔ k₀ ^ 2 = 1 := by
  have hpos : (1 : ℝ) + k₀ ^ 2 ≠ 0 := by positivity
  constructor
  · intro e
    have hu : 1 / (1 + k₀ ^ 2) * (1 + k₀ ^ 2) = 1 := one_div_mul_cancel hpos
    rw [e] at hu
    linarith
  · intro e
    rw [e]; norm_num

/-- … and then the phase of the field, `(2/3) k₀³`, is `2/3` (for the forward boost `k₀ > 0`). -/
theorem leg_phase_of_koide (k₀ : ℝ) (hk : 0 < k₀) (h : (1 : ℝ) / (1 + k₀ ^ 2) = 1 / 2) :
    2 / 3 * k₀ ^ 3 = 2 / 3 := by
  have h1 : k₀ ^ 2 = 1 := (leg_koide_iff k₀).1 h
  have h2 : k₀ = 1 := by nlinarith [sq_nonneg (k₀ - 1), sq_nonneg (k₀ + 1)]
  rw [h2]; norm_num

/-- At the unit boost the squared leg amplitude is `e^{-i(2/3 + π/4)}/√2`: Koide's modulus and
the flux of Brannen's neutrino formula. -/
theorem leg_sq_unit :
    (⟨Real.cos (2 / 3), -Real.sin (2 / 3)⟩ : ℂ) * ((1 : ℂ) + I * (1 : ℝ))⁻¹ =
      conj (unbiasedB (2 / 3 + Real.pi / 4)) := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [inv_one_add_I_mul]
  apply Complex.ext <;>
    simp [unbiasedB, Real.cos_add, Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four] <;>
    (first
      | linear_combination ((Real.sin (2 / 3) - Real.cos (2 / 3)) / 4) * h2
      | linear_combination ((Real.sin (2 / 3) + Real.cos (2 / 3)) / 4) * h2)

/-- Without the phase `π/4` of the free spreading: `e^{-2i/3}/√2`, the charged leptons. -/
theorem leg_sq_unit_charged :
    (⟨Real.cos (2 / 3), -Real.sin (2 / 3)⟩ : ℂ) * ((√2 / 2 : ℝ) : ℂ) = conj (unbiasedB (2 / 3)) := by
  apply Complex.ext <;> simp [unbiasedB] <;> ring

/-! ## Why the unit: spin ½ and spreading meet at one point -/

/-- For a three-fold symmetric triple with Gram matrix `circ(1, b, b̄)`, `b = ρ e^{iδ}`, the weak
value of one projector between the other two is `b̄²/b = ρ e^{-3iδ}`: the modulus of one hop with
the phase of the whole loop. -/
theorem weak_value_loop (ρ δ : ℝ) :
    conj (⟨ρ * Real.cos δ, ρ * Real.sin δ⟩ : ℂ) * conj (⟨ρ * Real.cos δ, ρ * Real.sin δ⟩ : ℂ) =
      (⟨ρ * Real.cos (3 * δ), -(ρ * Real.sin (3 * δ))⟩ : ℂ) * ⟨ρ * Real.cos δ, ρ * Real.sin δ⟩ := by
  have hsc := Real.sin_sq_add_cos_sq δ
  apply Complex.ext <;> simp [Real.cos_three_mul, Real.sin_three_mul] <;>
    (first
      | linear_combination (-4 * ρ ^ 2 * (Real.cos δ ^ 2 - Real.sin δ ^ 2)) * hsc
      | linear_combination (4 * ρ ^ 2 * (Real.cos δ ^ 2 - Real.sin δ ^ 2)) * hsc
      | linear_combination (-4 * ρ ^ 2 * Real.cos δ * Real.sin δ) * hsc)

/-- Spin ½ along the three axes of the cube: the weak value is `1/(1 + i)` (this is
`spinEta_key` of `FHQM.KoideSpin` read as a weak value). -/
theorem cube_weak_value : conj spinEta * conj spinEta = ((1 : ℂ) + I)⁻¹ * spinEta := by
  have hne : (1 : ℂ) + I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  calc conj spinEta * conj spinEta
      = conj spinEta * conj spinEta * (1 + I) * ((1 : ℂ) + I)⁻¹ := by field_simp
    _ = spinEta * ((1 : ℂ) + I)⁻¹ := by rw [spinEta_key]
    _ = ((1 : ℂ) + I)⁻¹ * spinEta := mul_comm _ _

/-- Wave-packet spreading: `W = 1/(1 + ik)` lies on the circle `|W|² = Re W`. -/
theorem spreading_circle (k : ℝ) :
    Complex.normSq (((1 : ℂ) + I * k)⁻¹) = (((1 : ℂ) + I * k)⁻¹).re := by
  rw [leg_sq_modulus, inv_one_add_I_mul]

/-- Three spin-½ kets span at most two dimensions, so their Gram determinant vanishes:
`1 − 3|W|² + 2|W|² Re W = 0`. On the spreading circle this leaves only `|W|² = 1/2` — Koide's
value, the unit boost — and the trivial `|W|² = 1`. -/
theorem spin_spread_unique (W : ℂ) (h1 : Complex.normSq W = W.re)
    (h2 : 1 - 3 * Complex.normSq W + 2 * Complex.normSq W * W.re = 0) :
    Complex.normSq W = 1 / 2 ∨ Complex.normSq W = 1 := by
  rw [← h1] at h2
  have h3 : (2 * Complex.normSq W - 1) * (Complex.normSq W - 1) = 0 := by linear_combination h2
  rcases mul_eq_zero.1 h3 with h | h
  · left; linarith
  · right; linarith

/-- The cube value satisfies both conditions. -/
theorem cube_on_both :
    Complex.normSq (((1 : ℂ) + I * (1 : ℝ))⁻¹) = (((1 : ℂ) + I * (1 : ℝ))⁻¹).re ∧
      1 - 3 * Complex.normSq (((1 : ℂ) + I * (1 : ℝ))⁻¹) +
        2 * Complex.normSq (((1 : ℂ) + I * (1 : ℝ))⁻¹) * (((1 : ℂ) + I * (1 : ℝ))⁻¹).re = 0 := by
  have hn : Complex.normSq (((1 : ℂ) + I * (1 : ℝ))⁻¹) = 1 / 2 := by
    rw [leg_sq_modulus]; norm_num
  have hr : (((1 : ℂ) + I * (1 : ℝ))⁻¹).re = 1 / 2 := by
    rw [← spreading_circle, hn]
  rw [hn, hr]
  norm_num

/-- The Gram determinant of a three-fold symmetric triple through its weak value `W = b̄²/b`. -/
theorem gram_det_weak (b W : ℂ) (hW : conj b * conj b = W * b) :
    (circ 1 b (conj b)).det =
      ((1 - 3 * Complex.normSq b + 2 * Complex.normSq b * W.re : ℝ) : ℂ) := by
  have hn : b * conj b = (Complex.normSq b : ℂ) := Complex.mul_conj b
  have hW' : b * b = conj W * conj b := by
    have := congrArg (starRingEnd ℂ) hW
    simpa using this
  have hre : W + conj W = ((2 * W.re : ℝ) : ℂ) := Complex.add_conj W
  rw [circ_det]
  push_cast at hre ⊢
  linear_combination (conj b) * hW + b * hW' + (W + conj W - 3) * hn +
    (Complex.normSq b : ℂ) * hre

/-- **Koide's value from spin ½ and spreading.** Three three-fold symmetric states in a
two-dimensional space (vanishing Gram determinant) whose weak value lies on the spreading circle
have `|b|² = 1/2` — or coincide (`|b|² = 1`). -/
theorem koide_from_spin_and_spread (b W : ℂ) (hb : b ≠ 0) (hW : conj b * conj b = W * b)
    (hdet : (circ 1 b (conj b)).det = 0) (hcircle : Complex.normSq W = W.re) :
    Complex.normSq b = 1 / 2 ∨ Complex.normSq b = 1 := by
  have hpos : Complex.normSq b ≠ 0 := (Complex.normSq_pos.2 hb).ne'
  have hnW : Complex.normSq W = Complex.normSq b := by
    have h := congrArg Complex.normSq hW
    simp only [map_mul, Complex.normSq_conj] at h
    exact (mul_right_cancel₀ hpos h).symm
  have h2 := gram_det_weak b W hW
  rw [hdet] at h2
  have h3 : 1 - 3 * Complex.normSq b + 2 * Complex.normSq b * W.re = 0 := by
    exact_mod_cast h2.symm
  rw [← hnW] at h3 ⊢
  exact spin_spread_unique W hcircle h3

/-- The same uniqueness in the language of the spin alone. For three spin-½ states along axes with
pairwise cosine `c` (three-fold symmetric), `Re(1/W) = (1 + 3c)/(1 + c)²`. The condition
`Re(1/W) = 1` — the path through the third state and the path through its orthogonal complement
are a quarter-turn out of phase, exactly the form `1 + ik` of a spreading wave packet — holds
only for perpendicular axes (`c = 0`, the cube) or coinciding ones (`c = 1`). -/
theorem quadrature_iff (c : ℝ) (h : c ≠ -1) : (1 + 3 * c) / (1 + c) ^ 2 = 1 ↔ c = 0 ∨ c = 1 := by
  have hne : (1 + c) ^ 2 ≠ 0 := pow_ne_zero 2 (by intro h0; exact h (by linarith))
  constructor
  · intro e
    rw [div_eq_iff hne] at e
    have e2 : c * (c - 1) = 0 := by linear_combination (-1 : ℝ) * e
    rcases mul_eq_zero.1 e2 with h1 | h1
    · left; exact h1
    · right; linarith
  · rintro (rfl | rfl) <;> norm_num

/-! ## Dirac against Majorana -/

/-- Two identical legs: the free factor `1/(1 + i) = e^{-iπ/4}/√2` keeps its phase. -/
theorem free_majorana : ((1 : ℂ) + I * (1 : ℝ))⁻¹ = conj (unbiasedB (Real.pi / 4)) := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [inv_one_add_I_mul]
  apply Complex.ext <;> simp [unbiasedB, Real.cos_pi_div_four, Real.sin_pi_div_four] <;>
    linear_combination (-1 / 4 : ℝ) * h2

/-- Legs with opposite geometric phases: `1/(1 + i)` and `1/(1 − i)` multiply to `1/2`, so the
hop number is the real `1/√2`. -/
theorem free_dirac : ((1 : ℂ) + I)⁻¹ * ((1 : ℂ) - I)⁻¹ = 1 / 2 := by
  have h : ((1 : ℂ) + I) * (1 - I) = 2 := by linear_combination (-1 : ℂ) * Complex.I_sq
  rw [← mul_inv, h]
  norm_num

end FHQM
