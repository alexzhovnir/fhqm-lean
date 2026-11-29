/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.KoideSecond

/-!
# The Airy cubic: where a phase of `2/3` radians lives

If the lepton angle is exactly `δ = 2/9`, then `cos δ` is transcendental (Lindemann), so no
polyhedron, finite group or polynomial potential can produce it (`docs/THETA_NOTE.md`). A mechanism
has to be *arc-like*: the angle must be a phase — an action, a flux, a period. This file records
the simplest place in mathematics where such a phase is a plain rational number and where, at the
same time, a three-fold structure is built in: the cubic `f(t) = t³/3 − t` of the Airy integral
`∫ exp(i f(t)) dt`.

**The three generations are the fibre of the cubic.**
* `airyW_cheb`: `f(2 cos θ) = (2/3) cos 3θ`;
* `airyW_generations`: the three numbers `t_k = 2 cos(δ + 2πk/3)` of Brannen's parametrization
  `√m_k = a (1 + t_k/√2)` (`brannen_airy`) are the three roots of `f(t) = (2/3) cos 3δ`;
* `airyW_fibre_bound`: the level stays between the two critical values `±2/3`.

**Its stationary-phase data are the lepton numbers.**
* `airyW_sub_min`, `airyW_sub_max`, `airyW_hasDerivAt`, `airyW_second`: the critical points are
  `t = ±1`, the critical values `∓2/3`, the second derivative `±2`;
* `airy_lepton_numbers`: the lepton angle `2/9` is a third of the critical value and Koide's `√2`
  is `2/√(f″)`;
* `saddleAmp_airy`, `unbiasedB_cube`, `lepton_loop_saddle`: the leading stationary-phase amplitude
  `|f″|^{-1/2} e^{i·2/3}` is the off-diagonal entry of the Koide matrix with the *loop* phase, and
  the product of the three hops with phase `2/9` each is one half of it.

Only the *leading* term of the stationary-phase expansion carries these numbers (the exact Airy
function at `−1` differs by 5 % and 36 %, `scripts/koide_bridges.py`); the missing third number,
the Maslov phase `π/4`, is the shift in Brannen's neutrino formula. This is a statement about where
to look for a mechanism, not a derivation.

**Three sectors, two dimensions.** Airy's equation `y″ = z y` is unchanged by `z ↦ ωz`, and its
solution space is two-dimensional, so the three solutions `Ai(z), Ai(ωz), Ai(ω²z)` are linearly
dependent with coefficients `(1, ω, ω²)` — the same relation as for the three spin-½ kets of
`FHQM.KoideSpin` (`spinKets_dependent`).
* `airyR`, `airy_dependence`, `airyR_cube`, `airyR_eigen_one`, `airyR_eigen_omega`: the map
  `y(z) ↦ y(ωz)` in the basis `(Ai(z), Ai(ωz))` has order three and eigenvalues `1, ω` — a
  rotation by 120° of a spin ½;
* `stokes_product`, `stokes_monodromy`: the three Stokes jumps of a simple turning point (each
  with multiplier `i`, the source of the Maslov phase) compose to `i σ_x` and cancel the formal
  monodromy.

**Exact objects with the same numbers.** The stationary-phase data above are exact data of two
elementary objects for a particle in a uniform field (units `ħ = 1`, `2m = 1`, `F = 1`):
* `fieldPhase`, `fieldPhase_one`, `fieldPhase_sub`: the momentum-space eigenfunction is exactly
  `exp(i (p³/3 − E p))`; at unit energy its phase is the cubic of this file;
* `kennardPhase`, `kennard_return`, `kennard_unit`, `bounce_energy_time`: the exact propagator for
  return to the starting point after the classical time `T = 2p₀` differs from the free one by
  the phase `(2/3) p₀³` — exactly `2/3` at unit energy (the full propagator adds the `π/4` of the
  free prefactor);
* `field_lepton_numbers`: amplitude `1/√(2p₀)` and phase `(2/3)p₀³` at `p₀ = 1` are the two lepton
  numbers (in this family flux × hopping probability is `p₀²/3`). What is not explained is why
  exactly one natural unit of energy.

**Second pass.**
* `propPhase`, `propPhase_round`, `propPhase_oneway`, `round_trip_modulus`: the exact amplitude of
  "there and back" against "one way" has modulus `1/√2` for every energy (spreading `T^{-1/2}` in
  one dimension at doubled time); `spread_koide`: in two dimensions the same count gives `Q = 1/2`.
  This is a *different* reading of Koide's number from the one of `FHQM.KoideUnitCell`, where the
  modulus is `1/√2` only at `k₀ = 1`; the two cannot both be its origin. The phases `−(2/3)p₀³` and
  `−p₀³/3` assume that the potential vanishes at the starting point.
* `field_family_invariant`, `field_family_koide`, `field_family_flux_eq_Q`: a second family, in the
  variable `t = p/p₀` with the large parameter `Λ = p₀³` — hopping probability `1/(2Λ)`, flux
  `2Λ/3`, product `1/3`; there Koide's value, `Λ = 1`, flux `2/3` and "flux `= Q`" are one and the
  same condition. It differs from the family of `field_lepton_numbers` by the Jacobian `p₀`, so
  "flux × hopping probability `= 1/3`" depends on the normalization of the integration variable.

The two families of this file and the one of `FHQM.KoideUnitCell` (modulus squared `1/(1 + k₀²)`,
phase `(2/3) k₀³`) are three different curves through the lepton point; none of them describes the
quarks (`docs/KOIDE_BRIDGES.md`).

**Koide as three-phase current.**
* `three_phase_rms`: the alternating parts `√2 a cos(θ + 2πk/3)` have root-mean-square `a`, equal
  to the constant part: Koide's relation says "RMS of the AC equals the DC";
* `three_phase_power`: the total `Σ m_k = 6a²` does not depend on the phase;
* `band_zero`: the band `1 + √2 cos p` vanishes at `p = 3π/4`; the electron sits at
  `p = 2/9 + 2π/3`, a distance `π/12 − 2/9` from it;
* `twist_cube`: the twisted shift `T = e^{iδ} P` has `T³ = e^{3iδ}`: the flux is the phase of the
  loop of three hops.
-/

namespace FHQM

open Complex Matrix ComplexConjugate

/-! ## The cubic and its fibre -/

/-- The phase of the Airy integral `∫ exp(i (t³/3 − t)) dt`. -/
noncomputable def airyW (t : ℝ) : ℝ := t ^ 3 / 3 - t

theorem airyW_cheb (θ : ℝ) : airyW (2 * Real.cos θ) = 2 / 3 * Real.cos (3 * θ) := by
  rw [airyW, Real.cos_three_mul]; ring

/-- The three generations are the three roots of `f(t) = (2/3) cos 3δ`. -/
theorem airyW_generations (δ : ℝ) :
    airyW (2 * Real.cos δ) = 2 / 3 * Real.cos (3 * δ) ∧
      airyW (2 * Real.cos (δ + 2 * Real.pi / 3)) = 2 / 3 * Real.cos (3 * δ) ∧
      airyW (2 * Real.cos (δ + 4 * Real.pi / 3)) = 2 / 3 * Real.cos (3 * δ) := by
  refine ⟨airyW_cheb δ, ?_, ?_⟩
  · rw [airyW_cheb, show 3 * (δ + 2 * Real.pi / 3) = 3 * δ + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  · rw [airyW_cheb, show 3 * (δ + 4 * Real.pi / 3) = 3 * δ + 2 * Real.pi + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_add_two_pi]

/-- Brannen's form in the variable of the cubic: `1 + √2 cos θ = 1 + t/√2` with `t = 2 cos θ`. -/
theorem brannen_airy (θ : ℝ) : 1 + √2 * Real.cos θ = 1 + 2 * Real.cos θ / √2 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : (√2 : ℝ) ≠ 0 := by positivity
  have h : 2 * Real.cos θ / √2 = √2 * Real.cos θ := by
    rw [div_eq_iff hp]; linear_combination (-(Real.cos θ)) * h2
  rw [h]

theorem airyW_fibre_bound (θ : ℝ) : |airyW (2 * Real.cos θ)| ≤ 2 / 3 := by
  rw [airyW_cheb, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
  have h := Real.abs_cos_le_one (3 * θ)
  linarith

/-! ## Critical points, critical values, Hessian -/

theorem airyW_one : airyW 1 = -(2 / 3) := by norm_num [airyW]

theorem airyW_neg_one : airyW (-1) = 2 / 3 := by norm_num [airyW]

/-- `t = 1` is a double root of `f(t) − f(1)`: a critical point, with `f″/2 = 1` there. -/
theorem airyW_sub_min (t : ℝ) : airyW t - airyW 1 = (t - 1) ^ 2 * (t + 2) / 3 := by
  simp only [airyW]; ring

theorem airyW_sub_max (t : ℝ) : airyW t - airyW (-1) = (t + 1) ^ 2 * (t - 2) / 3 := by
  simp only [airyW]; ring

theorem airyW_hasDerivAt (t : ℝ) : HasDerivAt airyW (t ^ 2 - 1) t := by
  have h := ((hasDerivAt_pow 3 t).div_const 3).sub (hasDerivAt_id t)
  have e : airyW = fun x : ℝ => x ^ 3 / 3 - id x := rfl
  rw [e]
  convert h using 1
  norm_num

theorem airyW_second (t : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2 - 1) (2 * t) t := by
  have h := (hasDerivAt_pow 2 t).sub_const 1
  convert h using 1
  norm_num

/-- The lepton numbers: the angle `2/9` is a third of the critical value, `√2` is `2/√(f″)`. -/
theorem airy_lepton_numbers : |airyW 1| / 3 = 2 / 9 ∧ 2 / √(2 : ℝ) = √2 := by
  constructor
  · rw [airyW_one, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]; norm_num
  · have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hp : (√2 : ℝ) ≠ 0 := by positivity
    rw [div_eq_iff hp]; linear_combination (-1 : ℝ) * h2

/-! ## The stationary-phase amplitude -/

/-- Leading stationary-phase amplitude `|f″|^{-1/2} e^{iS}` of a non-degenerate saddle with
Hessian `h` and action `S` (the Maslov phase `±π/4` not included). -/
noncomputable def saddleAmp (h S : ℝ) : ℂ := ⟨Real.cos S / √h, Real.sin S / √h⟩

/-- For the Airy cubic (`h = 2`, `S = 2/3`) the amplitude is `e^{2i/3}/√2`. -/
theorem saddleAmp_airy : saddleAmp 2 (2 / 3) = unbiasedB (2 / 3) := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : (√2 : ℝ) ≠ 0 := by positivity
  apply Complex.ext
  · show Real.cos (2 / 3) / √2 = √2 / 2 * Real.cos (2 / 3)
    rw [div_eq_iff hp]; linear_combination (-(Real.cos (2 / 3)) / 2) * h2
  · show Real.sin (2 / 3) / √2 = √2 / 2 * Real.sin (2 / 3)
    rw [div_eq_iff hp]; linear_combination (-(Real.sin (2 / 3)) / 2) * h2

/-- Three hops with phase `φ` each: modulus `(1/√2)³`, phase `3φ`. -/
theorem unbiasedB_cube (φ : ℝ) :
    unbiasedB φ * unbiasedB φ * unbiasedB φ =
      ⟨√2 / 4 * Real.cos (3 * φ), √2 / 4 * Real.sin (3 * φ)⟩ := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsc := Real.sin_sq_add_cos_sq φ
  apply Complex.ext <;>
    simp [unbiasedB, Real.cos_three_mul, Real.sin_three_mul] <;>
    (first
      | linear_combination
          (√2 / 8 * (Real.cos φ ^ 3 - 3 * Real.cos φ * Real.sin φ ^ 2)) * h2 -
            (3 * √2 * Real.cos φ / 4) * hsc
      | linear_combination
          (√2 / 8 * (3 * Real.cos φ ^ 2 * Real.sin φ - Real.sin φ ^ 3)) * h2 +
            (3 * √2 * Real.sin φ / 4) * hsc)

/-- The loop of three lepton hops (phase `2/9` each) is one half of the Airy saddle amplitude. -/
theorem lepton_loop_saddle :
    unbiasedB (2 / 9) * unbiasedB (2 / 9) * unbiasedB (2 / 9) =
      ⟨1 / 2 * (saddleAmp 2 (2 / 3)).re, 1 / 2 * (saddleAmp 2 (2 / 3)).im⟩ := by
  rw [unbiasedB_cube, saddleAmp_airy, show (3 : ℝ) * (2 / 9) = 2 / 3 by norm_num]
  apply Complex.ext <;> simp [unbiasedB] <;> ring

/-! ## Three sectors in a two-dimensional space -/

/-- The map `y(z) ↦ y(ωz)` on solutions of Airy's equation in the basis `(Ai(z), Ai(ωz))`:
`Ai(ωz) ↦ Ai(ω²z) = −ω Ai(z) − ω² Ai(ωz)`. -/
noncomputable def airyR : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -omega, -omega ^ 2]

/-- With the third solution `y₂ = −ω y₀ − ω² y₁`, the three satisfy `y₀ + ω y₁ + ω² y₂ = 0`. -/
theorem airy_dependence (y₀ y₁ : ℂ) :
    y₀ + omega * y₁ + omega ^ 2 * (-omega * y₀ - omega ^ 2 * y₁) = 0 := by
  linear_combination (-y₀ - omega * y₁) * omega_cube

theorem airyR_sq : airyR * airyR = !![-omega, -omega ^ 2; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [airyR, Matrix.mul_apply, Fin.sum_univ_two] <;>
    (first
      | linear_combination omega_cube
      | linear_combination omega * omega_cube)

theorem airyR_cube : airyR * airyR * airyR = 1 := by
  rw [airyR_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [airyR, Matrix.mul_apply, Fin.sum_univ_two] <;>
    (first
      | linear_combination omega_cube
      | linear_combination omega * omega_cube)

theorem airyR_eigen_one : airyR *ᵥ ![1, 1] = ![1, 1] := by
  ext i
  fin_cases i <;> simp [airyR, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination (-1 : ℂ) * omega_sq_add

theorem airyR_eigen_omega : airyR *ᵥ ![1, omega] = omega • ![1, omega] := by
  ext i
  fin_cases i <;> simp [airyR, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination (-omega) * omega_sq_add

/-- Stokes jump across an upper line. -/
def stokesU : Matrix (Fin 2) (Fin 2) ℂ := !![1, I; 0, 1]

/-- Stokes jump across a lower line. -/
def stokesL : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; I, 1]

/-- The three Stokes jumps around a simple turning point compose to `i σ_x`. -/
theorem stokes_product : stokesU * stokesL * stokesU = !![0, I; I, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [stokesU, stokesL, Matrix.mul_apply, Fin.sum_univ_two]

/-- … and cancel the formal monodromy `−i σ_x` of the WKB solutions: Airy functions are entire. -/
theorem stokes_monodromy : stokesU * stokesL * stokesU * !![0, -I; -I, 0] = 1 := by
  rw [stokes_product]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-! ## Koide as three-phase current -/

/-- The alternating parts have root-mean-square `a`: "RMS of the AC equals the DC". -/
theorem three_phase_rms (a θ : ℝ) :
    ((√2 * a * Real.cos θ) ^ 2 + (√2 * a * Real.cos (θ + 2 * Real.pi / 3)) ^ 2 +
      (√2 * a * Real.cos (θ + 4 * Real.pi / 3)) ^ 2) / 3 = a ^ 2 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs := design_sum_sq θ
  linear_combination
    (a ^ 2 / 3 * (Real.cos θ ^ 2 + Real.cos (θ + 2 * Real.pi / 3) ^ 2 +
      Real.cos (θ + 4 * Real.pi / 3) ^ 2)) * h2 + (2 * a ^ 2 / 3) * hs

/-- The total "power" `Σ m_k` does not depend on the phase angle. -/
theorem three_phase_power (a θ : ℝ) :
    (a * (1 + √2 * Real.cos θ)) ^ 2 + (a * (1 + √2 * Real.cos (θ + 2 * Real.pi / 3))) ^ 2 +
      (a * (1 + √2 * Real.cos (θ + 4 * Real.pi / 3))) ^ 2 = 6 * a ^ 2 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs := design_sum_sq θ
  have h1 := design_sum θ
  linear_combination
    (a ^ 2 * (Real.cos θ ^ 2 + Real.cos (θ + 2 * Real.pi / 3) ^ 2 +
      Real.cos (θ + 4 * Real.pi / 3) ^ 2)) * h2 + (2 * a ^ 2) * hs + (2 * √2 * a ^ 2) * h1

/-- The band `1 + √2 cos p` crosses zero at `p = 3π/4`. -/
theorem band_zero : 1 + √2 * Real.cos (3 * Real.pi / 4) = 0 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_four]
  linear_combination (-1 / 2 : ℝ) * h2

/-- The twisted shift `T = e^{iδ} P`. -/
noncomputable def twistT (δ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (⟨Real.cos δ, Real.sin δ⟩ : ℂ) • cycP

theorem smul_cycP_cube (z : ℂ) :
    (z • cycP) * (z • cycP) * (z • cycP) = (z * z * z) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  rw [← cycP_pow_three]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_assoc]

/-- Three hops close the loop: `T³ = e^{3iδ}`. -/
theorem twist_cube (δ : ℝ) :
    twistT δ * twistT δ * twistT δ =
      (⟨Real.cos (3 * δ), Real.sin (3 * δ)⟩ : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  have hsc := Real.sin_sq_add_cos_sq δ
  have hz : (⟨Real.cos δ, Real.sin δ⟩ : ℂ) * ⟨Real.cos δ, Real.sin δ⟩ * ⟨Real.cos δ, Real.sin δ⟩ =
      ⟨Real.cos (3 * δ), Real.sin (3 * δ)⟩ := by
    apply Complex.ext <;> simp [Real.cos_three_mul, Real.sin_three_mul] <;>
      (first
        | linear_combination (-3 * Real.cos δ) * hsc
        | linear_combination (3 * Real.sin δ) * hsc)
  rw [twistT, smul_cycP_cube, hz]

/-! ## The same numbers in exact objects: momentum space and the propagator -/

/-- Phase of the momentum-space eigenfunction `exp(i (p³/3 − E p))` of a particle of energy
`E = p₀²` in a uniform field (units `ħ = 1`, `2m = 1`, `F = 1`). This is exact: in the momentum
representation the linear potential is a first-order operator. -/
noncomputable def fieldPhase (p₀ p : ℝ) : ℝ := p ^ 3 / 3 - p₀ ^ 2 * p

theorem fieldPhase_one (p : ℝ) : fieldPhase 1 p = airyW p := by
  simp [fieldPhase, airyW]

/-- The classical momentum `p₀` is a critical point of the phase; the value there is minus the
one-way action `(2/3) p₀³`, the second derivative is `2 p₀`. -/
theorem fieldPhase_sub (p₀ p : ℝ) :
    fieldPhase p₀ p - -(2 / 3 * p₀ ^ 3) = (p - p₀) ^ 2 * (p + 2 * p₀) / 3 := by
  simp only [fieldPhase]; ring

/-- Kennard's cubic phase: the exact propagator in a uniform field, for return to the starting
point after time `T`, differs from the free one by the phase `−F² T³/(24 m)` (`ħ = 1`). -/
noncomputable def kennardPhase (m F T : ℝ) : ℝ := F ^ 2 * T ^ 3 / (24 * m)

/-- At the classical return time `T = 2p₀` the Kennard phase is the one-way action. -/
theorem kennard_return (p₀ : ℝ) : kennardPhase (1 / 2) 1 (2 * p₀) = 2 / 3 * p₀ ^ 3 := by
  simp only [kennardPhase]; ring

/-- At unit energy the phase is exactly `2/3`. -/
theorem kennard_unit : kennardPhase (1 / 2) 1 2 = 2 / 3 := by
  norm_num [kennardPhase]

/-- Energy times period is three times the one-way action (the potential is linear). -/
theorem bounce_energy_time (p₀ : ℝ) : p₀ ^ 2 * (2 * p₀) = 3 * (2 / 3 * p₀ ^ 3) := by ring

/-- One object, one parameter: amplitude `1/√(2p₀)` and phase `(2/3) p₀³`. At `p₀ = 1` these are
Koide's `1/√2` and the lepton flux `2/3 = 3·(2/9)`. -/
theorem field_lepton_numbers :
    saddleAmp (2 * 1) (2 / 3 * 1 ^ 3) = unbiasedB (3 * (2 / 9)) := by
  rw [show (2 : ℝ) * 1 = 2 by norm_num, show (2 / 3 : ℝ) * 1 ^ 3 = 2 / 3 by norm_num,
    show (3 : ℝ) * (2 / 9) = 2 / 3 by norm_num]
  exact saddleAmp_airy

/-! ## Second pass: the exact round trip, the family relation, what `Λ = 1` is equivalent to -/

/-- Phase of the exact propagator in a uniform field (units `ħ = 1`, `2m = 1`, `F = 1`), without
the `−π/4` of the prefactor `(4πiT)^{-1/2}`. -/
noncomputable def propPhase (x x' T : ℝ) : ℝ :=
  (x - x') ^ 2 / (4 * T) - T * (x + x') / 2 - T ^ 3 / 12

/-- There and back (launch with momentum `p₀`, return after `T = 2p₀`): phase `−(2/3) p₀³`. -/
theorem propPhase_round (p₀ : ℝ) : propPhase 0 0 (2 * p₀) = -(2 / 3 * p₀ ^ 3) := by
  simp only [propPhase]; ring

/-- One way (to the top `x = p₀²` in time `p₀`): phase `−p₀³/3`, half of the round trip. -/
theorem propPhase_oneway (p₀ : ℝ) (h : p₀ ≠ 0) : propPhase (p₀ ^ 2) 0 p₀ = -(p₀ ^ 3 / 3) := by
  simp only [propPhase]; field_simp; ring

/-- The modulus of "there and back" against "one way" is `1/√2` for every energy: the prefactor
`(4πT)^{-1/2}` at doubled time. Numerically this is Koide's `1/√2` (one of two different readings,
see the module docstring). -/
theorem round_trip_modulus (t : ℝ) (ht : 0 < t) :
    √(4 * Real.pi * t) / √(4 * Real.pi * (2 * t)) = 1 / √2 := by
  have h : √(4 * Real.pi * t) ≠ 0 := Real.sqrt_ne_zero'.2 (by positivity)
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  rw [show 4 * Real.pi * (2 * t) = 2 * (4 * Real.pi * t) by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp

/-- Koide's ratio for a hopping amplitude `2^{-d/2}` (spreading in `d` dimensions over doubled
time): `d = 1` gives `2/3`, `d = 2` gives `1/2`, the value of Descartes' circle theorem. -/
theorem spread_koide :
    (1 + 2 * (1 / 2 : ℝ) ^ 1) / 3 = 2 / 3 ∧ (1 + 2 * (1 / 2 : ℝ) ^ 2) / 3 = 1 / 2 := by norm_num

/-- Stationary-phase family (hopping probability `1/(2Λ)`, flux `2Λ/3`): flux times hopping
probability is `1/3`, with no parameter. -/
theorem field_family_invariant (Λ : ℝ) (h : Λ ≠ 0) : 2 * Λ / 3 * (1 / (2 * Λ)) = 1 / 3 := by
  field_simp

/-- In this family Koide's value of the hopping probability holds exactly at `Λ = 1`. -/
theorem field_family_koide (Λ : ℝ) (h : Λ ≠ 0) : 1 / (2 * Λ) = 1 / 2 ↔ Λ = 1 := by
  constructor
  · intro e
    have hu : 1 / (2 * Λ) * (2 * Λ) = 1 := one_div_mul_cancel (mul_ne_zero (by norm_num) h)
    rw [e] at hu
    linarith
  · rintro rfl; norm_num

/-- … and exactly there the flux equals Koide's ratio `Q = (1 + 2|b|²/a²)/3`. -/
theorem field_family_flux_eq_Q (Λ : ℝ) (h : 0 < Λ) :
    (1 + 2 * (1 / (2 * Λ))) / 3 = 2 * Λ / 3 ↔ Λ = 1 := by
  have h0 : Λ ≠ 0 := h.ne'
  have e1 : 2 * (1 / (2 * Λ)) = 1 / Λ := by field_simp
  have hu : 1 / Λ * Λ = 1 := one_div_mul_cancel h0
  constructor
  · intro e
    rw [e1] at e
    have e2 : 1 + 1 / Λ = 2 * Λ := by linarith
    have e3 : (Λ - 1) * (2 * Λ + 1) = 0 := by linear_combination (-Λ) * e2 + hu
    rcases mul_eq_zero.1 e3 with h1 | h1
    · linarith
    · linarith
  · rintro rfl; norm_num

end FHQM
