/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.KoideGenerations

/-!
# One exact amplitude: the unit cell of a particle in a uniform field

**Status (after an independent review, 2026-11-29).** This file records an exactly computable
amplitude whose numbers reproduce the two lepton numbers when two continuous parameters are set to
one and several discrete choices are made. It is a parametrization with exact parts, not a
derivation; the choices are listed below and in `docs/KOIDE_MECHANISM.md`.

Take the canonical pair `[q, k] = i` in which the Hamiltonian of a particle in a uniform field is
`H = k² + q` (`q = i d/dk`), and the Gaussian `ψ₀(k) = π^{-1/4} e^{-k²/2}`. One *leg* is: boost the
momentum by `k₀`, let the state evolve until the turning point (time `k₀`), translate it back by
the distance travelled (`k₀²`).

**What is proved about the leg.**
* `legBoost`, `legEvolve`, `legShift`: the three operations in the momentum representation;
  `legEvolve_zero`, `legEvolve_schrodinger`: `legEvolve` satisfies `i ∂ₜφ = k² φ + i ∂ₖφ` with the
  given initial state;
* `leg_operator` (its polynomial core is `leg_is_free_times_phase`): the composition of the three
  operations is multiplication by `exp(−i(k₀ k² + k₀³/3))` — free evolution for the time `k₀`
  times the number `e^{-i k₀³/3}`, on every state;
* `leg_overlap`, `leg_amplitude`: the overlap with the Gaussian is
  `𝒜₁(k₀) = (1 + i k₀)^{-1/2} · e^{-i k₀³/3}` (times `√π`: the states here are not normalized).

An independent check in the position representation (through the propagator) is in
`scripts/koide_bridges.py`.

**The numbers.** The square, the product of two separate legs, is `(1 + i k₀)^{-1} e^{-2i k₀³/3}`:
* `leg_sq_modulus`: the modulus squared is `1/(1 + k₀²)` — the spreading of a wave packet;
* `leg_koide_iff`: it equals Koide's `1/2` iff `k₀² = 1`;
* `leg_sq_unit`: at `k₀ = 1` the squared amplitude is `e^{-i(2/3 + π/4)}/√2`: Koide's `1/√2` and
  the flux `2/3 + π/4` of Brannen's *conjectured* neutrino formula (data: `+1.3…1.9σ`);
* `leg_sq_unit_charged`: the same number with the phase `π/4` removed by hand is `e^{-2i/3}/√2`,
  the number of the charged leptons (a restatement of definitions, not a result).

**Parameter count: two, not none.** For a packet of width `s` the leg amplitude is
`(1 + i k₀/s²)^{-1/2} e^{-i k₀³/3}` (`leg_amplitude_width`, `leg_width_kappa`). With the spreading
parameter `κ = k₀/s²` and the force in the packet's own units `f = s³`, the two-leg modulus squared
is `1/(1 + κ²)` and the force phase is `(2/3) f² κ³` (`leg_two_parameters`). The two measured lepton
numbers fix `κ = 1.000007(15)` and `f² κ³ = 1.00001(3)` (fully correlated: both come from `m_τ`).
Two numbers, two parameters; the unit Gaussian above is the choice `f = 1`.

**Choices the numbers depend on.**
* *The zero of energy* (`leg_energy_zero`): the phase `−k₀³/3` of a leg assumes `V = 0` at the
  centre of the packet; for `H + c` it is `−k₀³/3 − c k₀` (zero at the turning point: `+2k₀³/3`).
  The convention-free classical content is the phase-space area of the leg, `(2/3) k₀³`
  (`leg_area`: Archimedes' quadrature of the parabola); the convention-free (geometric) phase of
  one leg is `(2/3) k₀³ + k₀/2 − ½ arctan k₀`, which is `0.774` at `k₀ = 1` (numerical, script).
  Constructions in which the loop phase is a genuine geometric phase of three actual states miss
  the lepton point: for three coherent states on a triangle in phase space `|b| = exp(−Φ/√3)`, and
  Koide's modulus gives the flux `(√3/2) ln 2 ≈ 0.600` (`coherent_triangle`,
  `coherent_triangle_koide`, `coherent_triangle_misses`); squeezed, thermal and spin-`j` coherent
  states miss it as well (numerical, script).
* *Two separate legs*, not two consecutive ones (`leg_twice`: consecutive legs are free evolution
  for the time `2k₀`, with overlap `(1 + 2i k₀)^{-1/2}`).
* *A Gaussian state in one dimension.* Other states, dimensions or numbers of legs give
  `(1 + ik)^{-p}` with `p ≠ 1`; then the spin-½ condition below gives `|b|² = 0.654, 0.415, 0.363,
  0.305` for `p = 1/2, 3/2, 2, 3` instead of `1/2` (numerical, script).
* *The phase `π/4`* is kept for the neutrinos and removed for the charged leptons.
* The eigenvalues of the circulant are read as `√m`, not as `m`.

**Spin ½ and spreading.** The loop number of a three-fold symmetric circulant is `b̄²/b`
(`weak_value_loop`). For spin ½ along three axes with pairwise cosine `c` it is the weak value
`tr(P₁P₃P₂)/tr(P₁P₂)`, and `Re(1/W) = (1 + 3c)/(1 + c)²` (`spin_volume_sq`, `spin_weak_inverse`,
`spin_weak_quadrature`); for the cube it is `1/(1 + i)` (`cube_weak_trace`, `cube_weak_value`). The
spreading factor `1/(1 + ik)` lies on the circle `|W|² = Re W` (`spreading_circle`). A number on
that circle with vanishing Gram determinant has `|W|² = 1/2` or `1` (`spin_spread_unique`,
`cube_on_both`, `gram_det_weak`, `koide_from_spin_and_spread`, `quadrature_iff`).

This is a reformulation, not an explanation. For a spin-½ triple the distance from the circle is
`(n − 1)(2n − 1)/(2n)` with `n = |W|²` (`circle_defect`), so the premise "on the circle" is
equivalent to the conclusion. The content is the postulate that one number is both a spin-½ weak
value and a Gaussian overlap with `p = 1`.

Moreover the final numbers of the model are *not* spin-½ weak values. With the force phase `Φ` the
Gram determinant is `(√2/2) cos Φ − 1/2` (`unbiased_det_angle`): positive for the charged leptons
(`lepton_flux_inside`), negative for the neutrino number (`neutrino_flux_outside`), where
`circ(1, b, b̄)` has a negative eigenvalue (`neutrino_root_negative`: the known negative root of
Brannen's formula) and is not the Gram matrix of any three states. The spin-½ condition is used
only to select the modulus.

**Dirac against Majorana — a reading, not a derivation.** Two identical legs keep the factor
`1/(1 + i) = e^{-iπ/4}/√2` (`free_majorana`): `2/3 + π/4`. The charged-lepton number is the same
without `π/4`; it would be obtained if one of the two legs carried the opposite geometric phase
(`free_dirac`) while the phase of the field were unchanged. This is assumed: in the wave-packet
picture the opposite spreading phase means reversed time, which would reverse the phase of the
field as well.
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

/-- The polynomial core of `leg_operator`: in the momentum representation the three operations of
a leg multiply the wave function by `exp(-i[((k + k₀)³ − k³)/3 − k k₀²])`, and this exponent is
`k₀ k² + k₀³/3`: free evolution for the time `k₀` and the constant `k₀³/3`. -/
theorem leg_is_free_times_phase (k k₀ : ℝ) :
    ((k + k₀) ^ 3 - k ^ 3) / 3 - k * k₀ ^ 2 = k₀ * k ^ 2 + k₀ ^ 3 / 3 := by ring

/-! ## The three operations of a leg -/

/-- Boost by `k₀`: the momentum wave function is shifted. -/
def legBoost (k₀ : ℝ) (ψ : ℝ → ℂ) : ℝ → ℂ := fun k => ψ (k - k₀)

/-- Evolution for the time `t` under `H = k² + q`, `q = i d/dk`:
`ψ(k) ↦ ψ(k + t) · exp(−i[(k + t)³ − k³]/3)` (`legEvolve_schrodinger`). -/
noncomputable def legEvolve (t : ℝ) (ψ : ℝ → ℂ) : ℝ → ℂ :=
  fun k => ψ (k + t) * Complex.exp (-(I * ((((k : ℂ) + t) ^ 3 - (k : ℂ) ^ 3) / 3)))

/-- Translation back by the distance `d`: multiplication by `e^{i d k}`. -/
noncomputable def legShift (d : ℝ) (ψ : ℝ → ℂ) : ℝ → ℂ :=
  fun k => Complex.exp (I * ((d : ℂ) * (k : ℂ))) * ψ k

theorem legEvolve_zero (ψ : ℝ → ℂ) : legEvolve 0 ψ = ψ := by
  funext k
  simp [legEvolve]

/-- `legEvolve` solves the Schrödinger equation of a particle in a uniform field in the momentum
representation: `i ∂ₜφ = k² φ + i ∂ₖφ`. -/
theorem legEvolve_schrodinger (ψ : ℝ → ℂ) (ψ' : ℂ) (k t : ℝ) (hψ : HasDerivAt ψ ψ' (k + t)) :
    ∃ dt dk : ℂ, HasDerivAt (fun s : ℝ => legEvolve s ψ k) dt t ∧
      HasDerivAt (fun x : ℝ => legEvolve t ψ x) dk k ∧
      I * dt = (k : ℂ) ^ 2 * legEvolve t ψ k + I * dk := by
  -- the phase as a function of the time
  have hpt : HasDerivAt (fun z : ℂ => -(I * ((((k : ℂ) + z) ^ 3 - (k : ℂ) ^ 3) / 3)))
      (-(I * (((k : ℂ) + t) ^ 2))) (t : ℂ) := by
    have h1 : HasDerivAt (fun z : ℂ => (k : ℂ) + z) 1 (t : ℂ) := (hasDerivAt_id _).const_add _
    have h2 := ((h1.pow 3).sub_const ((k : ℂ) ^ 3)).div_const 3
    have h3 := (h2.const_mul I).neg
    convert h3 using 1
    ring
  have het := (hpt.cexp).comp_ofReal
  -- the phase as a function of the momentum
  have hpk : HasDerivAt (fun z : ℂ => -(I * (((z + (t : ℂ)) ^ 3 - z ^ 3) / 3)))
      (-(I * (((k : ℂ) + t) ^ 2 - (k : ℂ) ^ 2))) (k : ℂ) := by
    have h1 : HasDerivAt (fun z : ℂ => z + (t : ℂ)) 1 (k : ℂ) := (hasDerivAt_id _).add_const _
    have h2 := (((h1.pow 3).sub (hasDerivAt_pow 3 (k : ℂ))).div_const 3)
    have h3 := (h2.const_mul I).neg
    convert h3 using 1
    ring
  have hek := (hpk.cexp).comp_ofReal
  have hst : HasDerivAt (fun s : ℝ => ψ (k + s)) ψ' t := hψ.comp_const_add k t
  have hsk : HasDerivAt (fun x : ℝ => ψ (x + t)) ψ' k := hψ.comp_add_const k t
  refine ⟨_, _, hst.mul het, hsk.mul hek, ?_⟩
  simp only [legEvolve]
  linear_combination (-(ψ (k + t) * Complex.exp (-(I * ((((k : ℂ) + t) ^ 3 - (k : ℂ) ^ 3) / 3))) *
    (k : ℂ) ^ 2)) * Complex.I_sq

/-- **One leg is free motion times a number.** Boost by `k₀`, evolution for the time `k₀`,
translation back by `k₀²`: on every state this is multiplication by `exp(−i(k₀ k² + k₀³/3))`, free
evolution for the time `k₀` times the number `e^{-i k₀³/3}`. -/
theorem leg_operator (ψ : ℝ → ℂ) (k k₀ : ℝ) :
    legShift (k₀ ^ 2) (legEvolve k₀ (legBoost k₀ ψ)) k =
      Complex.exp (-(I * (k₀ * (k : ℂ) ^ 2 + k₀ ^ 3 / 3))) * ψ k := by
  simp only [legShift, legEvolve, legBoost, add_sub_cancel_right]
  rw [mul_comm (ψ k), ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The Gaussian of the canonical pair, not normalized: `e^{-k²/2}`. -/
noncomputable def legVacuum (k : ℝ) : ℂ := Complex.exp (-((k : ℂ) ^ 2) / 2)

/-- The overlap of the Gaussian with its image under one leg: the integral of `leg_amplitude`. -/
theorem leg_overlap (k₀ : ℝ) :
    ∫ k : ℝ, conj (legVacuum k) * legShift (k₀ ^ 2) (legEvolve k₀ (legBoost k₀ legVacuum)) k =
      Complex.exp (-(I * (k₀ ^ 3 / 3))) * ((Real.pi : ℂ) / (1 + I * k₀)) ^ (1 / 2 : ℂ) := by
  have e : ∀ k : ℝ,
      conj (legVacuum k) * legShift (k₀ ^ 2) (legEvolve k₀ (legBoost k₀ legVacuum)) k =
        Complex.exp (-(k : ℂ) ^ 2) * Complex.exp (-(I * (k₀ * (k : ℂ) ^ 2 + k₀ ^ 3 / 3))) := by
    intro k
    rw [leg_operator]
    have hc : conj (legVacuum k) = legVacuum k := by
      simp [legVacuum, ← Complex.exp_conj, map_ofNat]
    have hsq : legVacuum k * legVacuum k = Complex.exp (-(k : ℂ) ^ 2) := by
      simp only [legVacuum]
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [hc, ← hsq]
    ring
  simp_rw [e]
  exact leg_amplitude k₀

/-- Two consecutive legs are free evolution for the time `2k₀` (overlap `(1 + 2i k₀)^{-1/2}`), not
the square of one leg: taking the product of two separate overlaps is a choice of the model. -/
theorem leg_twice (ψ : ℝ → ℂ) (k k₀ : ℝ) :
    legShift (k₀ ^ 2) (legEvolve k₀ (legBoost k₀
        (legShift (k₀ ^ 2) (legEvolve k₀ (legBoost k₀ ψ))))) k =
      Complex.exp (-(I * (2 * k₀ * (k : ℂ) ^ 2 + 2 * (k₀ ^ 3 / 3)))) * ψ k := by
  rw [leg_operator, leg_operator, ← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-! ## Parameter count and conventions -/

/-- A packet of general width `s`: the Gaussian integral with `e^{-s²k²}`. -/
theorem leg_amplitude_width (s T : ℝ) (hs : 0 < s) :
    ∫ k : ℝ, Complex.exp (-((s : ℂ) ^ 2 * (k : ℂ) ^ 2)) *
        Complex.exp (-(I * (T * (k : ℂ) ^ 2 + T ^ 3 / 3))) =
      Complex.exp (-(I * (T ^ 3 / 3))) * ((Real.pi : ℂ) / ((s : ℂ) ^ 2 + I * T)) ^ (1 / 2 : ℂ) := by
  have hb : 0 < ((s : ℂ) ^ 2 + I * T).re := by
    have : ((s : ℂ) ^ 2 + I * T).re = s ^ 2 := by
      simp [pow_two]
    rw [this]; positivity
  have h := integral_gaussian_complex hb
  have e : ∀ k : ℝ, Complex.exp (-((s : ℂ) ^ 2 * (k : ℂ) ^ 2)) *
      Complex.exp (-(I * (T * (k : ℂ) ^ 2 + T ^ 3 / 3))) =
      Complex.exp (-(I * (T ^ 3 / 3))) * Complex.exp (-((s : ℂ) ^ 2 + I * T) * (k : ℂ) ^ 2) := by
    intro k
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  simp_rw [e]
  rw [integral_const_mul, h]

/-- The free factor of a packet of width `s` depends on the spreading parameter `κ = T/s²` only. -/
theorem leg_width_kappa (s T : ℝ) (hs : s ≠ 0) :
    (s : ℂ) ^ 2 / ((s : ℂ) ^ 2 + I * T) = ((1 : ℂ) + I * ((T / s ^ 2 : ℝ) : ℂ))⁻¹ := by
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs
  have hden : (s : ℂ) ^ 2 + I * T ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [pow_two] at this
    exact hs this
  rw [eq_comm, inv_eq_iff_eq_inv, inv_div]
  push_cast
  field_simp

/-- **Two parameters, not none.** With the spreading parameter `κ = k₀/s²` and the force in the
packet's own units `f = s³`, the two-leg force phase `(2/3) k₀³` is `(2/3) f² κ³`. -/
theorem leg_two_parameters (κ s : ℝ) : 2 / 3 * (κ * s ^ 2) ^ 3 = 2 / 3 * (s ^ 3) ^ 2 * κ ^ 3 := by
  ring

/-- The phase of a leg depends on the zero of energy: for `H = k² + q + c` the exponent gains
`c k₀`. The value `k₀³/3` assumes that the potential vanishes at the centre of the packet. -/
theorem leg_energy_zero (k k₀ c : ℝ) :
    ((k + k₀) ^ 3 - k ^ 3) / 3 + c * k₀ - k * k₀ ^ 2 = k₀ * k ^ 2 + k₀ ^ 3 / 3 + c * k₀ := by ring

/-- The convention-free classical content of the `2/3`: the phase-space area `∮ k dq` enclosed by
one leg (trajectory `k = k₀ − t`, `dq = 2(k₀ − t) dt`) is two thirds of the bounding rectangle
`k₀ · k₀²` — Archimedes' quadrature of the parabola. -/
theorem leg_area (k₀ : ℝ) :
    ∫ t in (0 : ℝ)..k₀, (k₀ - t) * (2 * (k₀ - t)) = 2 / 3 * (k₀ * k₀ ^ 2) := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) k₀,
      HasDerivAt (fun t : ℝ => -(2 / 3 * (k₀ - t) ^ 3)) ((k₀ - x) * (2 * (k₀ - x))) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => k₀ - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub k₀
    have h2 := ((h1.pow 3).const_mul (2 / 3 : ℝ)).neg
    convert h2 using 1
    ring
  have hint : IntervalIntegrable (fun t : ℝ => (k₀ - t) * (2 * (k₀ - t))) volume 0 k₀ := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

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

/-- The same number with the phase `π/4` of the free spreading removed by hand (the factor
`1/(1 + i)` replaced by its modulus `√2/2`): `e^{-2i/3}/√2`, the charged leptons. A restatement of
definitions, not a result. -/
theorem leg_sq_unit_charged :
    (⟨Real.cos (2 / 3), -Real.sin (2 / 3)⟩ : ℂ) * ((√2 / 2 : ℝ) : ℂ) = conj (unbiasedB (2 / 3)) := by
  apply Complex.ext <;> simp [unbiasedB] <;> ring

/-! ## Why the unit: spin ½ and spreading meet at one point -/

/-- For `b = ρ e^{iδ}`: `b̄² = ρ e^{-3iδ} · b`, i.e. `b̄²/b = ρ e^{-3iδ}` — the modulus of one hop with
the phase of the whole loop. This is an identity for the entries of the circulant `circ(1, b, b̄)`;
when that circulant is the Gram matrix of three states it is the weak value `⟨1|P₃|2⟩/⟨1|2⟩` (for
spin ½ see `spin_weak_quadrature`, `cube_weak_trace`). -/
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
`1 − 3|W|² + 2|W|² Re W = 0`. On the spreading circle this leaves only `|W|² = 1/2` and the
trivial `|W|² = 1`. By `circle_defect` the two premises together are equivalent to the conclusion:
this is a reformulation of Koide's value, not an explanation of it. -/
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

/-- For a spin-½ triple (vanishing Gram determinant) the distance of the weak value from the
spreading circle is `(n − 1)(2n − 1)/(2n)`, `n = |W|²`: on such triples "`W` lies on the spreading
circle" is *equivalent* to "Koide's value or coincidence". -/
theorem circle_defect (W : ℂ) (hn : Complex.normSq W ≠ 0)
    (h2 : 1 - 3 * Complex.normSq W + 2 * Complex.normSq W * W.re = 0) :
    Complex.normSq W - W.re =
      (Complex.normSq W - 1) * (2 * Complex.normSq W - 1) / (2 * Complex.normSq W) := by
  rw [eq_div_iff (mul_ne_zero two_ne_zero hn)]
  linear_combination (-1 : ℝ) * h2

/-- The neutrino number of the model is not a spin-½ weak value, and not a Gram matrix at all: for
the flux `2/3 + π/4` the determinant `(√2/2) cos Φ − 1/2` of `unbiased_det_angle` is negative. -/
theorem neutrino_flux_outside : √2 / 2 * Real.cos (2 / 3 + Real.pi / 4) - 1 / 2 < 0 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hlt : Real.cos (2 / 3 + Real.pi / 4) < Real.cos (Real.pi / 4) := by
    apply Real.cos_lt_cos_of_nonneg_of_le_pi
    · linarith [Real.pi_pos]
    · linarith [Real.pi_gt_three]
    · linarith
  rw [Real.cos_pi_div_four] at hlt
  nlinarith

/-- … because one eigenvalue of `circ(1, b, b̄)` — one "root of a mass" in Brannen's neutrino
formula, `δ = 2/9 + π/12` — is negative. -/
theorem neutrino_root_negative :
    1 + √2 * Real.cos (2 / 9 + Real.pi / 12 + 2 * Real.pi / 3) < 0 := by
  have hpos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hz := band_zero
  have hlt : Real.cos (2 / 9 + Real.pi / 12 + 2 * Real.pi / 3) < Real.cos (3 * Real.pi / 4) := by
    apply Real.cos_lt_cos_of_nonneg_of_le_pi
    · linarith [Real.pi_pos]
    · linarith [Real.pi_gt_three]
    · linarith
  nlinarith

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

/-- **Koide's value from spin ½ and spreading** (a reformulation, see `circle_defect`). Three
three-fold symmetric states in a two-dimensional space (vanishing Gram determinant) whose weak
value lies on the spreading circle have `|b|² = 1/2` — or coincide (`|b|² = 1`). -/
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

/-- The squared oriented volume of three unit vectors with pairwise cosine `c` (the Gram
determinant of the vectors): `1 − 3c² + 2c³ = (1 − c)²(1 + 2c)`. -/
theorem spin_volume_sq (l m n : ℝ × ℝ × ℝ) (c : ℝ)
    (hl : l.1 ^ 2 + l.2.1 ^ 2 + l.2.2 ^ 2 = 1) (hm : m.1 ^ 2 + m.2.1 ^ 2 + m.2.2 ^ 2 = 1)
    (hn : n.1 ^ 2 + n.2.1 ^ 2 + n.2.2 ^ 2 = 1)
    (hln : l.1 * n.1 + l.2.1 * n.2.1 + l.2.2 * n.2.2 = c)
    (hnm : n.1 * m.1 + n.2.1 * m.2.1 + n.2.2 * m.2.2 = c)
    (hml : m.1 * l.1 + m.2.1 * l.2.1 + m.2.2 * l.2.2 = c) :
    (l.1 * (n.2.1 * m.2.2 - n.2.2 * m.2.1) + l.2.1 * (n.2.2 * m.1 - n.1 * m.2.2)
      + l.2.2 * (n.1 * m.2.1 - n.2.1 * m.1)) ^ 2 = 1 - 3 * c ^ 2 + 2 * c ^ 3 := by
  have key : (l.1 * (n.2.1 * m.2.2 - n.2.2 * m.2.1) + l.2.1 * (n.2.2 * m.1 - n.1 * m.2.2)
      + l.2.2 * (n.1 * m.2.1 - n.2.1 * m.1)) ^ 2 =
      (l.1 ^ 2 + l.2.1 ^ 2 + l.2.2 ^ 2) * (m.1 ^ 2 + m.2.1 ^ 2 + m.2.2 ^ 2) *
          (n.1 ^ 2 + n.2.1 ^ 2 + n.2.2 ^ 2)
        + 2 * (l.1 * n.1 + l.2.1 * n.2.1 + l.2.2 * n.2.2) *
          (n.1 * m.1 + n.2.1 * m.2.1 + n.2.2 * m.2.2) * (m.1 * l.1 + m.2.1 * l.2.1 + m.2.2 * l.2.2)
        - (l.1 ^ 2 + l.2.1 ^ 2 + l.2.2 ^ 2) * (n.1 * m.1 + n.2.1 * m.2.1 + n.2.2 * m.2.2) ^ 2
        - (m.1 ^ 2 + m.2.1 ^ 2 + m.2.2 ^ 2) * (l.1 * n.1 + l.2.1 * n.2.1 + l.2.2 * n.2.2) ^ 2
        - (n.1 ^ 2 + n.2.1 ^ 2 + n.2.2 ^ 2) * (m.1 * l.1 + m.2.1 * l.2.1 + m.2.2 * l.2.2) ^ 2 := by
    ring
  rw [key, hl, hm, hn, hln, hnm, hml]
  ring

/-- The inverse of the number `((1 + 3c)/4 + i V/4)/((1 + c)/2)` for `V² = 1 − 3c² + 2c³`:
real part `(1 + 3c)/(1 + c)²`, imaginary part `−V/(1 + c)²`. -/
theorem spin_weak_inverse (c V : ℝ) (hc : c ≠ -1) (hV : V ^ 2 = 1 - 3 * c ^ 2 + 2 * c ^ 3) :
    ((⟨(1 + 3 * c) / 4, V / 4⟩ : ℂ) / (((1 + c) / 2 : ℝ) : ℂ))⁻¹ =
      ⟨(1 + 3 * c) / (1 + c) ^ 2, -(V / (1 + c) ^ 2)⟩ := by
  have h1 : (1 + c) ≠ 0 := by intro h; exact hc (by linarith)
  have h1C : (((1 + c) / 2 : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.2
    intro h; exact h1 (by linarith)
  apply inv_eq_of_mul_eq_one_right
  rw [div_mul_eq_mul_div, div_eq_one_iff_eq h1C]
  apply Complex.ext <;> simp <;> field_simp <;> nlinarith [hV]

/-- For three spin-½ states along unit axes with pairwise cosine `c`, the weak value
`W = ⟨l|P_n|m⟩/⟨l|m⟩ = tr(P_l P_n P_m)/tr(P_l P_m)` has `Re(1/W) = (1 + 3c)/(1 + c)²`. -/
theorem spin_weak_quadrature (l m n : ℝ × ℝ × ℝ) (c : ℝ) (hc : c ≠ -1)
    (hl : l.1 ^ 2 + l.2.1 ^ 2 + l.2.2 ^ 2 = 1) (hm : m.1 ^ 2 + m.2.1 ^ 2 + m.2.2 ^ 2 = 1)
    (hn : n.1 ^ 2 + n.2.1 ^ 2 + n.2.2 ^ 2 = 1)
    (hln : l.1 * n.1 + l.2.1 * n.2.1 + l.2.2 * n.2.2 = c)
    (hnm : n.1 * m.1 + n.2.1 * m.2.1 + n.2.2 * m.2.2 = c)
    (hml : m.1 * l.1 + m.2.1 * l.2.1 + m.2.2 * l.2.2 = c) :
    (((spinProj l * spinProj n * spinProj m).trace / (spinProj l * spinProj m).trace)⁻¹).re =
      (1 + 3 * c) / (1 + c) ^ 2 := by
  have hlm : l.1 * m.1 + l.2.1 * m.2.1 + l.2.2 * m.2.2 = c := by rw [← hml]; ring
  have hV := spin_volume_sq l m n c hl hm hn hln hnm hml
  rw [spinProj_triple, spinProj_overlap, hln, hnm, hml, hlm,
    show (1 + c + c + c) / 4 = (1 + 3 * c) / 4 by ring, spin_weak_inverse c _ hc hV]

/-- The cube: for the axes `x, z, y` (in this order) the weak value of the projectors themselves is
`1/(1 + i)`. -/
theorem cube_weak_trace :
    (spinProj (1, 0, 0) * spinProj (0, 0, 1) * spinProj (0, 1, 0)).trace /
        (spinProj (1, 0, 0) * spinProj (0, 1, 0)).trace = ((1 : ℂ) + I)⁻¹ := by
  rw [spinProj_triple, spinProj_overlap]
  symm
  apply inv_eq_of_mul_eq_one_right
  apply Complex.ext <;> simp <;> norm_num

/-- The same reformulation in the language of the spin alone. For three spin-½ states along axes
with pairwise cosine `c`, `Re(1/W) = (1 + 3c)/(1 + c)²` (`spin_weak_quadrature`). The condition
`Re(1/W) = 1` — the form `1 + ik` of the two-leg Gaussian overlap — holds only for perpendicular
axes (`c = 0`, the cube) or coinciding ones (`c = 1`). -/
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

/-- The two-leg free factor `1/(1 + i)` and its conjugate multiply to `1/2`: this is
`W · W̄ = |W|²`. The statement about two single legs with opposite geometric phases is its square
root, `(1 + i)^{-1/2} (1 − i)^{-1/2} = 1/√2`: the hop number would be the real `1/√2`. -/
theorem free_dirac : ((1 : ℂ) + I)⁻¹ * ((1 : ℂ) - I)⁻¹ = 1 / 2 := by
  have h : ((1 : ℂ) + I) * (1 - I) = 2 := by linear_combination (-1 : ℂ) * Complex.I_sq
  rw [← mul_inv, h]
  norm_num

/-! ## A phase without conventions: three actual states -/

/-- Three coherent states at the vertices of an equilateral triangle in phase space (mean number
`μ`, `α_k = α ω^k`): their Gram matrix is `circ(1, b, b̄)` with `b = exp(μ(ω − 1))`, of modulus
`e^{-3μ/2}` and phase `(√3/2) μ`. Here the loop phase is a genuine geometric phase — the area of
the triangle in units of `ħ` — and no zero of energy enters. -/
theorem coherent_triangle (μ : ℝ) :
    Complex.exp ((μ : ℂ) * (omega - 1)) =
      ⟨Real.exp (-(3 * μ / 2)) * Real.cos (√3 / 2 * μ),
        Real.exp (-(3 * μ / 2)) * Real.sin (√3 / 2 * μ)⟩ := by
  have h : (μ : ℂ) * (omega - 1) = ((-(3 * μ / 2) : ℝ) : ℂ) + ((√3 / 2 * μ : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [omega] <;> ring
  have key : Complex.exp (((-(3 * μ / 2) : ℝ) : ℂ) + ((√3 / 2 * μ : ℝ) : ℂ) * I) =
      ((Real.exp (-(3 * μ / 2)) : ℝ) : ℂ) *
        (((Real.cos (√3 / 2 * μ) : ℝ) : ℂ) + ((Real.sin (√3 / 2 * μ) : ℝ) : ℂ) * I) := by
    rw [Complex.exp_add, Complex.exp_mul_I, Complex.ofReal_exp, Complex.ofReal_cos,
      Complex.ofReal_sin]
  rw [h, key]
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im] <;>
    ring

/-- In that family modulus and flux `Φ = (3√3/2) μ` are tied without a parameter,
`|b| = exp(−Φ/√3)`; Koide's modulus `√2/2` forces the flux `(√3/2) ln 2`. -/
theorem coherent_triangle_koide (Φ : ℝ) :
    Real.exp (-(Φ / √3)) = √2 / 2 ↔ Φ = √3 / 2 * Real.log 2 := by
  have h3 : (√3 : ℝ) ≠ 0 := by positivity
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2p : (0 : ℝ) < √2 := by positivity
  have hval : Real.exp (-(Real.log 2 / 2)) = √2 / 2 := by
    rw [Real.exp_neg, Real.exp_half, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    field_simp
    linarith
  constructor
  · intro e
    rw [← hval] at e
    have e' := Real.exp_injective e
    field_simp at e'
    field_simp
    linarith
  · rintro rfl
    rw [← hval]
    congr 1
    field_simp

/-- … and that flux, `≈ 0.6003`, is not the lepton flux `2/3`: the convention-free construction
misses the lepton point (by 10 %; the data exclude it by thousands of standard deviations). -/
theorem coherent_triangle_misses : √3 / 2 * Real.log 2 < 2 / 3 := by
  have hl : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : (√3 : ℝ) < 1.7321 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h30 : (0 : ℝ) < √3 := by positivity
  nlinarith

end FHQM
