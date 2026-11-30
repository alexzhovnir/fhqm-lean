/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.GaussianModes

/-!
# Which Gaussian weight? Coherent states in the Fock representation

Sequences `c : ℕ → ℂ` are amplitudes in the number basis. The ladder operators
`(a c)_n = √(n+1) c_{n+1}` (`ann`) and `(a† c)_n = √n c_{n-1}` (`cre`) satisfy the canonical
commutation relation `[a, a†] = 1` (`ccr`).

* `vacuum_overlap_of_eigen`: **any** normalized eigenvector of this `a` with eigenvalue `z` has
  vacuum overlap `|c₀|² = e^{-|z|²}` — a Gaussian in the label `z` with weight exactly `1`.
  Only the eigen-equation and the normalization are assumed.
* `vacuum_overlap_of_eigen_scaled`: if states are labelled by the eigenvalue `w` of `λ·a`
  instead (`w = λz`), the weight becomes `1/|λ|²`.
* `vacuum_overlap_real_quadratures`: for the textbook real quadratures `w = q + ip`
  (`λ = √2`, `[q, p] = i`) the weight is `1/2`, and the cell volume is `2π`
  (`gaussVol_half_two`), not `π`.
* `ccr_rescaled`: the relation `[a, a†] = 1` alone does not fix the normalization — the pair
  `(μ a, μ⁻¹ a†)` satisfies it for every `μ ≠ 0`. What singles out `ann` is that `cre` is its
  adjoint (not formalized here).

**Conclusion (honest scope).** The weight `α` of `FHQM.GaussianModes` is the normalization of
the phase-space label. `α = 1` (volume `π` per complex mode) is the complex-amplitude
convention `z`; `α = 1/2` (volume `2π`) is the real-quadrature convention `q, p`. Both are
standard. So this module explains what the choice `α = 1` *means*; it does not prove that
nature, or the theory, must make it.
* `coh`: the coherent state `c_n(z) = e^{-|z|²/2} zⁿ/√(n!)` exists (`coh_annihilation`,
  `coh_normalized`).
* `vacuum_phase_volume`: `∫_ℂ |⟨0|z⟩|² d²z = π = gaussVol 1 2` in the coordinate `z`.
  Physical reading (interpretation, not a Lean theorem): with `z = (q + ip)/√(2ħ)` one has
  `d²z = dq dp/(2ħ)`, so "`π` per mode in `z`" is the same statement as "one quantum state per
  phase-space cell `h = 2πħ`" in `(q, p)`.

Not formalized: uniqueness of the Fock representation (Stone–von Neumann), Hilbert-space
structure beyond square-summability of the amplitudes.
-/

namespace FHQM

open Real

/-- Annihilation operator on number-basis amplitudes: `(a c)_n = √(n+1) c_{n+1}`. -/
noncomputable def ann (c : ℕ → ℂ) (n : ℕ) : ℂ := (Real.sqrt ((n : ℝ) + 1) : ℂ) * c (n + 1)

/-- Creation operator on number-basis amplitudes: `(a† c)_n = √n c_{n-1}`, `(a† c)_0 = 0`. -/
noncomputable def cre (c : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => (Real.sqrt ((n : ℝ) + 1) : ℂ) * c n

theorem sqrt_mul_self_complex {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) = (x : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx]

/-- Canonical commutation relation `[a, a†] = 1` on amplitudes. -/
theorem ccr (c : ℕ → ℂ) (n : ℕ) : ann (cre c) n - cre (ann c) n = c n := by
  cases n with
  | zero =>
    simp only [ann, cre, sub_zero]
    rw [← mul_assoc, sqrt_mul_self_complex (by positivity)]
    push_cast; ring
  | succ k =>
    simp only [ann, cre]
    rw [← mul_assoc, ← mul_assoc, sqrt_mul_self_complex (by positivity),
      sqrt_mul_self_complex (by positivity)]
    push_cast; ring

theorem sqrt_factorial_succ (n : ℕ) :
    Real.sqrt ((n + 1).factorial : ℝ) = Real.sqrt ((n : ℝ) + 1) * Real.sqrt (n.factorial : ℝ) := by
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Real.sqrt_mul (by positivity)]

theorem sqrt_factorial_ne_zero (n : ℕ) : (Real.sqrt (n.factorial : ℝ) : ℂ) ≠ 0 := by
  have : 0 < Real.sqrt (n.factorial : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast n.factorial_pos)
  exact_mod_cast this.ne'

theorem sqrt_succ_ne_zero (n : ℕ) : (Real.sqrt ((n : ℝ) + 1) : ℂ) ≠ 0 := by
  have : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  exact_mod_cast this.ne'

/-- Eigenvectors of the annihilation operator: `c_n = c₀ zⁿ / √(n!)`. -/
theorem eigen_formula {c : ℕ → ℂ} {z : ℂ} (heig : ∀ n, ann c n = z * c n) (n : ℕ) :
    c n = c 0 * z ^ n / (Real.sqrt (n.factorial : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := sqrt_succ_ne_zero n
    have h2 := sqrt_factorial_ne_zero n
    have h := heig n
    rw [ann, ih] at h
    have h3 : c (n + 1) = z * (c 0 * z ^ n / (Real.sqrt (n.factorial : ℝ) : ℂ)) /
        (Real.sqrt ((n : ℝ) + 1) : ℂ) := by
      rw [eq_div_iff h1, mul_comm]; exact h
    rw [h3, sqrt_factorial_succ]
    push_cast
    field_simp
    ring

theorem norm_sq_eigen {c : ℕ → ℂ} {z : ℂ} (heig : ∀ n, ann c n = z * c n) (n : ℕ) :
    ‖c n‖ ^ 2 = ‖c 0‖ ^ 2 * ((‖z‖ ^ 2) ^ n / (n.factorial : ℝ)) := by
  rw [eigen_formula heig n, norm_div, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  ring

theorem hasSum_exp_series (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

/-- Any normalized eigenvector of the annihilation operator with eigenvalue `z` has vacuum
overlap `|c₀|² = e^{-|z|²}`: a Gaussian of weight exactly `1` in the phase-space label. -/
theorem vacuum_overlap_of_eigen {c : ℕ → ℂ} {z : ℂ} (heig : ∀ n, ann c n = z * c n)
    (hnorm : HasSum (fun n => ‖c n‖ ^ 2) 1) : ‖c 0‖ ^ 2 = Real.exp (-‖z‖ ^ 2) := by
  have hs : HasSum (fun n : ℕ => ‖c 0‖ ^ 2 * ((‖z‖ ^ 2) ^ n / (n.factorial : ℝ)))
      (‖c 0‖ ^ 2 * Real.exp (‖z‖ ^ 2)) := (hasSum_exp_series (‖z‖ ^ 2)).mul_left _
  have hfun : (fun n => ‖c n‖ ^ 2) =
      fun n : ℕ => ‖c 0‖ ^ 2 * ((‖z‖ ^ 2) ^ n / (n.factorial : ℝ)) :=
    funext (norm_sq_eigen heig)
  rw [hfun] at hnorm
  have h1 : ‖c 0‖ ^ 2 * Real.exp (‖z‖ ^ 2) = 1 := hs.unique hnorm
  rw [Real.exp_neg]
  exact eq_inv_of_mul_eq_one_left h1

/-- If states are labelled by the eigenvalue `w` of `λ·a`, the Gaussian weight is `1/|λ|²`. -/
theorem vacuum_overlap_of_eigen_scaled {c : ℕ → ℂ} {lam w : ℂ} (hlam : lam ≠ 0)
    (heig : ∀ n, lam * ann c n = w * c n) (hnorm : HasSum (fun n => ‖c n‖ ^ 2) 1) :
    ‖c 0‖ ^ 2 = Real.exp (-(‖w‖ ^ 2 / ‖lam‖ ^ 2)) := by
  have h : ∀ n, ann c n = w / lam * c n := by
    intro n
    have := heig n
    field_simp
    linear_combination this
  rw [vacuum_overlap_of_eigen h hnorm, norm_div, div_pow]

/-- Textbook real quadratures `w = q + ip`, i.e. `w = √2·z`: the weight is `1/2`. -/
theorem vacuum_overlap_real_quadratures {c : ℕ → ℂ} {w : ℂ}
    (heig : ∀ n, (Real.sqrt 2 : ℂ) * ann c n = w * c n)
    (hnorm : HasSum (fun n => ‖c n‖ ^ 2) 1) : ‖c 0‖ ^ 2 = Real.exp (-‖w‖ ^ 2 / 2) := by
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    exact_mod_cast this.ne'
  rw [vacuum_overlap_of_eigen_scaled h2 heig hnorm, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
  congr 1
  ring

/-- The commutation relation alone does not fix the normalization of the ladder operators:
`(μ a, μ⁻¹ a†)` satisfies `[·,·] = 1` for every `μ ≠ 0`. -/
theorem ccr_rescaled {μ : ℂ} (hμ : μ ≠ 0) (c : ℕ → ℂ) (n : ℕ) :
    μ * ann (fun k => μ⁻¹ * cre c k) n - μ⁻¹ * cre (fun k => μ * ann c k) n = c n := by
  have key : μ * ann (fun k => μ⁻¹ * cre c k) n - μ⁻¹ * cre (fun k => μ * ann c k) n =
      ann (cre c) n - cre (ann c) n := by
    cases n with
    | zero => simp only [ann, cre, mul_zero, sub_zero]; field_simp
    | succ k => simp only [ann, cre]; field_simp
  rw [key]
  exact ccr c n

/-- Fock amplitudes of the coherent state `|z⟩`: `c_n(z) = e^{-|z|²/2} zⁿ / √(n!)`. -/
noncomputable def coh (z : ℂ) (n : ℕ) : ℂ :=
  (Real.exp (-‖z‖ ^ 2 / 2) : ℂ) * z ^ n / (Real.sqrt (n.factorial : ℝ) : ℂ)

/-- The coherent state is an eigenvector of the annihilation operator. -/
theorem coh_annihilation (z : ℂ) (n : ℕ) :
    (Real.sqrt ((n : ℝ) + 1) : ℂ) * coh z (n + 1) = z * coh z n := by
  unfold coh
  rw [sqrt_factorial_succ]
  push_cast
  have h1 := sqrt_succ_ne_zero n
  have h2 := sqrt_factorial_ne_zero n
  field_simp
  ring

theorem coh_vacuum (z : ℂ) : ‖coh z 0‖ ^ 2 = Real.exp (-‖z‖ ^ 2) := by
  unfold coh
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, Real.sqrt_one,
    Complex.ofReal_one, div_one]
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, sq, ← Real.exp_add]
  congr 1
  ring

/-- The coherent state is normalized. -/
theorem coh_normalized (z : ℂ) : HasSum (fun n => ‖coh z n‖ ^ 2) 1 := by
  have hfun : (fun n => ‖coh z n‖ ^ 2) =
      fun n : ℕ => ‖coh z 0‖ ^ 2 * ((‖z‖ ^ 2) ^ n / (n.factorial : ℝ)) :=
    funext (norm_sq_eigen (coh_annihilation z))
  rw [hfun, coh_vacuum]
  have h := (hasSum_exp_series (‖z‖ ^ 2)).mul_left (Real.exp (-‖z‖ ^ 2))
  rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h

/-- Phase-space volume of the vacuum overlap of coherent states: `∫_ℂ |⟨0|z⟩|² d²z = π`. -/
theorem vacuum_phase_volume : ∫ z : ℂ, ‖coh z 0‖ ^ 2 = π := by
  simp_rw [coh_vacuum]
  have h := Complex.integral_exp_neg_rpow (p := 2) (by norm_num)
  simp_rw [Real.rpow_two] at h
  rw [h]
  norm_num [Real.Gamma_two]

/-- One complex mode = two real quadratures of weight `1`. -/
theorem vacuum_phase_volume_eq_gaussVol : ∫ z : ℂ, ‖coh z 0‖ ^ 2 = gaussVol 1 2 := by
  rw [vacuum_phase_volume, gaussVol_one_two]

end FHQM
