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

(`leg_amplitude`; the reduction of the three operations to this integral is elementary and is
checked numerically in `scripts/koide_bridges.py`). Its square, the amplitude of two independent
legs, is `(1 + i k₀)^{-1} e^{-2i k₀³/3}`:

* `leg_sq_modulus`: the modulus squared is `1/(1 + k₀²)` — the spreading of a wave packet;
* `leg_koide_iff`: it equals Koide's `1/2` iff `k₀² = 1`: the boost is the unit of the canonical
  pair (the momentum amplitude of the vacuum itself), the leg lasts one spreading time;
* `leg_sq_unit`: at `k₀ = 1` the squared amplitude is exactly `e^{-i(2/3 + π/4)}/√2`: Koide's
  `1/√2` and the flux `2/3 + π/4` of Brannen's neutrino formula;
* `leg_sq_unit_charged`: without the phase `π/4` of the free spreading it is `e^{-2i/3}/√2`, the
  number of the charged leptons.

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

end FHQM
