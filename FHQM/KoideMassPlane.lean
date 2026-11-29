/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.KoideNeutrino

/-!
# Why a constant force: energy is linear in mass

In `FHQM.KoideDirac` the assumption `Λ = 1` of the cycle turned out to contain a second one: the
force must be constant all the way (a spring would give `π/4`, a sudden stop `1`). Here that second
assumption is replaced by an identification.

Let the coordinate of the cycle be the mass itself, `q = m` (natural units), and `k` its conjugate.
* `rest_energy_force`: in `H = m + k²` the 'potential' is the rest energy `E = m c²`; its slope,
  the 'force', is the constant `1`. Then `dk/dt = −1`: the conjugate of the mass is (minus) the
  proper time, and the phase of the cycle is the rest-mass phase `∫ m dτ`.
* `mass_ramp`, `mass_ramp_phase`: with unit kick the mass grows as `m(t) = 1 − (1 − t)²` and
  `∫₀¹ m dt = 2/3`.
* `amplitude_circle`: in the amplitude `x = √m` the same path is the unit circle
  `x² + (1 − t)² = 1`: the zero-point orbit of an oscillator in the root-mass.
* `intensity_weight`, `wallis_two`, `wallis_three`: the quarter of that circle has area `π/4` in
  the amplitude plane (`∫ cos²`) and `2/3` in the mass plane (`∫ cos³`, weight `2x`): the massless
  value and the lepton value are the same curve measured in `√m` and in `m`.

What is left of `Λ = 1` is one number: (largest mass) × (duration) `= ħ`, one Compton time. It is
not derived here, and the identification `q = m` is an assumption, not a theorem of physics.
-/

namespace FHQM

open Real MeasureTheory

/-- The rest energy is linear in the mass: the slope of `m ↦ m + k²` is `1` for every `k`. -/
theorem rest_energy_force (m k : ℝ) : HasDerivAt (fun μ : ℝ => μ + k ^ 2) 1 m := by
  simpa using (hasDerivAt_id' m).add_const (k ^ 2)

/-- Energy conservation with unit kick and unit force: `m(t) + (1 − t)² = 1`. -/
theorem mass_ramp (t : ℝ) : (1 - (1 - t) ^ 2) + (1 - t) ^ 2 = 1 := by ring

/-- The rest-mass phase of the ramp: `∫₀¹ (1 − (1 − t)²) dt = 2/3`. -/
theorem mass_ramp_phase : ∫ t in (0 : ℝ)..1, (1 - (1 - t) ^ 2) = 2 / 3 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => t ^ 2 - t ^ 3 / 3) (1 - (1 - x) ^ 2) x := by
    intro x _
    have h := (hasDerivAt_pow 2 x).sub ((hasDerivAt_pow 3 x).div_const 3)
    convert h using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num

/-- In the amplitude `x = √m` the ramp is the unit circle: `(√m)² + (1 − t)² = 1`. -/
theorem amplitude_circle (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    √(1 - (1 - t) ^ 2) ^ 2 + (1 - t) ^ 2 = 1 := by
  have h : 0 ≤ 1 - (1 - t) ^ 2 := by
    obtain ⟨h0, h1⟩ := ht
    nlinarith
  rw [Real.sq_sqrt h]
  ring

/-- The weight `2x` of the mass plane: `∫₀^a 2x dx = a²`. With `a = √(1 − k²)` the quarter disc
weighted by `2x` is the region under the parabola `1 − k²` (`cell_area_parabola`). -/
theorem intensity_weight (a : ℝ) : ∫ x in (0 : ℝ)..a, 2 * x = a ^ 2 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) a, HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    intro x _
    simpa using hasDerivAt_pow 2 x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- The quarter circle in the amplitude plane: `∫₀^{π/2} cos² = π/4` (Wallis). -/
theorem wallis_two : ∫ s in (0 : ℝ)..(π / 2), Real.cos s ^ 2 = π / 4 := by
  rw [integral_cos_sq]
  simp
  ring

/-- The same quarter in the mass plane: `∫₀^{π/2} cos³ = 2/3` (Wallis). -/
theorem wallis_three : ∫ s in (0 : ℝ)..(π / 2), Real.cos s ^ 3 = 2 / 3 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (π / 2),
      HasDerivAt (fun s : ℝ => Real.sin s - Real.sin s ^ 3 / 3) (Real.cos x ^ 3) x := by
    intro x _
    have h := (Real.hasDerivAt_sin x).sub (((Real.hasDerivAt_sin x).pow 3).div_const 3)
    convert h using 1
    have hcs := Real.sin_sq_add_cos_sq x
    have : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by linarith
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one]
    rw [this]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp
  norm_num

end FHQM
