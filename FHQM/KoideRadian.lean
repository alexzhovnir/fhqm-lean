/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.KoideViviani

/-!
# Where one radian comes out by itself

`FHQM.KoideViviani` reduced every reading of the angle to one question: why one radian. Here are
exact places where a unit of one radian is produced, not inserted.

* `hemisphere_height`, `hemisphere_mean_angle`: the mean polar angle of a point of a hemisphere,
  weighted by area, is exactly one radian (`∫ ϑ sin ϑ = ∫ sin ϑ = 1` over a quarter turn).
* `quarter_nutation`: a unit vector goes from the pole to the equator with colatitude and azimuth
  advancing uniformly, azimuth/colatitude `= c`. The region between its path, its initial meridian
  and the equator has the area `c`: a geometric phase equal to a ratio of two frequencies.
* `twist_phase_per_radian`: a boundary condition twisted by `2π/N` per circuit is a phase of `σ/N`
  at the angular position `σ`: the `π` cancels. `quarter_nutation_twist`: for the `Z₃` twist the
  two directions of motion (chiralities) of the lowest mode differ in frequency by `2/3` of the
  fundamental, and the quarter nutation at the fundamental frequency sweeps `2/3`.
* `zeno_parabola_le`, `zeno_half`, `rabi_half`, `zeno_area`: for two levels the probability to stay
  is `cos² s`, `s = ΔE·t/ħ`; the parabola `1 − s²` is its universal short-time form. The parabola
  reaches `1/2` at `s = 1/√2` and has area `2/3` up to its zero at `s = 1`; the cosine reaches
  `1/2` at `π/4` and has area `π/4` (`wallis_two`). Here `s ∈ [0, 1]` is the amplitude of the new
  state: the unit is the normalisation of the state.
* `chiral_rest_modulus`: for any evolution diagonal in chirality the amplitude from a chirality
  eigenstate to the rest state has modulus exactly `1/√2`; its phase is the energy times the time.

None of this derives the angle: each place still needs one identification (which time, which
frequency, why the phase is that integral).
-/

namespace FHQM

open Real MeasureTheory

theorem hemisphere_height : ∫ ϑ in (0 : ℝ)..(π / 2), Real.sin ϑ = 1 := by
  rw [integral_sin]
  simp

/-- **The mean polar angle over a hemisphere is one radian.** -/
theorem hemisphere_mean_angle : ∫ ϑ in (0 : ℝ)..(π / 2), ϑ * Real.sin ϑ = 1 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (π / 2),
      HasDerivAt (fun ϑ : ℝ => Real.sin ϑ - ϑ * Real.cos ϑ) (x * Real.sin x) x := by
    intro x _
    have h := (Real.hasDerivAt_sin x).sub ((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x))
    convert h using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

/-- **Quarter nutation.** The area swept between the path, the initial meridian and the equator is
the ratio `c` of the two rates. -/
theorem quarter_nutation (c : ℝ) : ∫ ϑ in (0 : ℝ)..(π / 2), c * (ϑ * Real.sin ϑ) = c := by
  rw [intervalIntegral.integral_const_mul, hemisphere_mean_angle, mul_one]

/-- A twist of `2π/N` per circuit is a phase `σ/N` at the angular position `σ`. -/
theorem twist_phase_per_radian (N σ : ℝ) (hN : N ≠ 0) : 2 * π / N / (2 * π) * σ = σ / N := by
  have hπ : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp

/-- For the `Z₃` twist the splitting of the two chiralities of the lowest mode is `2·(1/3)` of the
fundamental frequency; the quarter nutation at the fundamental frequency sweeps `2/3`. -/
theorem quarter_nutation_twist :
    ∫ ϑ in (0 : ℝ)..(π / 2), 2 * (1 / 3 : ℝ) * (ϑ * Real.sin ϑ) = 2 / 3 := by
  rw [quarter_nutation]
  norm_num

/-- The parabola lies below the exact two-level law. -/
theorem zeno_parabola_le (s : ℝ) : 1 - s ^ 2 ≤ Real.cos s ^ 2 := by
  have h := Real.sin_sq_le_sq (x := s)
  have h1 := Real.sin_sq_add_cos_sq s
  linarith

theorem zeno_half : 1 - (1 / √2 : ℝ) ^ 2 = 1 / 2 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [div_pow, h2]
  norm_num

theorem rabi_half : Real.cos (π / 4) ^ 2 = 1 / 2 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [Real.cos_pi_div_four, div_pow, h2]
  norm_num

/-- Area under the parabola up to its zero: `2/3`. -/
theorem zeno_area : ∫ s in (0 : ℝ)..1, (1 - s ^ 2) = 2 / 3 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => s - s ^ 3 / 3) (1 - x ^ 2) x := by
    intro x _
    have h := (hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 3)
    convert h using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num

/-- The amplitude from a chirality eigenstate to the rest state after an evolution diagonal in
chirality, `(1/√2)·e^{−iEt}`, has modulus `1/√2` for every energy and time. -/
theorem chiral_rest_modulus (E t : ℝ) :
    ‖((1 / √2 : ℝ) : ℂ) * Complex.exp (-(Complex.I * ((E * t : ℝ) : ℂ)))‖ = 1 / √2 := by
  rw [norm_mul, Complex.norm_exp]
  simp

/-- **A correction to the cone reading of `cone_scale_free`.** If the phase is really collected
while a front travels outward from the apex, its rate at the distance `ρ` is the cost `(2/3)/ρ`, and
the collected phase between `a` and `b` is `(2/3) log(b/a)`: two thirds per `e`-fold of the
distance, not `2/3` at every distance. The unit then is one `e`-fold instead of one radian. -/
theorem cone_front_phase (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫ ρ in a..b, (2 / 3 : ℝ) * ρ⁻¹ = 2 / 3 * Real.log (b / a) := by
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha hb]

end FHQM
