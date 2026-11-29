/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.KoideSpin
import FHQM.KoideInvariants

/-!
# The second number of the charged-lepton spectrum

Three masses give two pure numbers. One is the Koide value `Q = 2/3`; the other fixes the position
on the Koide circle — the angle `δ` in `√mₖ ∝ 1 + √2 cos(δ + 2πk/3)`, empirically `2/9`.
This file records the exact algebra behind two published attempts to derive the second number
and two readings of the angle. Numbers and the comparison with data: `scripts/koide_second.py`,
`docs/KOIDE_SECOND.md`.

**The vacuum of Y. Sumino** (arXiv:0812.2103). The square roots of the masses are the eigenvalues
of a `3 × 3` field `Φ` with components `Φ⁰ : Φ² : Φ⁸ = 1 : s : x`, `s² + x² = 1` (the Koide
condition), and the angle is fixed by minimising `tr(Φ Φᵀ Φ* Φ†)`.
* `sumV1`, `sumV2`, `sumV3`: the eigenvalues; `sumino_unit`, `sumino_koide`: unit sum of squares
  and `Q = 2/3` for every `x`;
* `sumino_brannen`: with `s = cos χ`, `x = sin χ`, `χ = π/6 - δ` they are the Koide circle
  `(1 + √2 cos(δ + 2πk/3))/√6`;
* `suminoPhi`, `suminoPhi_eigen`: the matrix (a spin-1 operator `u + b·J_z` on two axes and `w`
  on the third) and its eigenvectors; `suminoPhi_potential`: on it the potential is
  `2(u² - b²)² + w⁴`, i.e. `v₂⁴ + 2v₁²v₃²` (in masses: `m_μ² + 2 m_e m_τ`);
* `sumino_potential`: on the Koide circle this is `(8x⁴ + 8x² - 4√2·x + 1)/24`;
* `sumino_minimum`, `sumino_minimum_unique`: its only minimum is the root of
  `8x³ + 4x - √2 = 0` (the equation of the paper); `sumino_root_bounds`: `0.2997 < x₀ < 0.2998`;
* `lepton_x_bounds`: for the lepton angle `δ = 2/9` the same quantity is
  `sin(π/6 - 2/9) ∈ (0.2967, 0.2969)` — the vacuum of the paper is not the lepton point
  (it gives `m_μ/m_e` wrong by 15 %).

**The second relation of Y. Koide** (Phys. Lett. B 777 (2018) 131): `det Φ/(tr Φ)³ = 1/486`.
* `koide_kappa`: on the Koide circle `det/(tr)³ = (√2/2·cos 3δ - 1/2)/27`;
* `koide_kappa_iff`: the relation says `cos 3δ = 5√2/9` — an algebraic value
  (numerically `δ = 0.22234`, eighteen standard deviations from the measured angle).

**Two readings of the angle.**
* `circ_dipole_quadrupole`: the matrix with eigenvalues `1 + √2 cos(δ + 2πk/3)` is
  `1 + (√2/2)(cos δ · quadM + sin δ · dipM)`: a real symmetric part (`quadM`) and an imaginary
  antisymmetric part (`dipM`, `dipM_transpose`, `dipM_hermitian`); `δ` is the angle between them.
  The splitting of the two light masses comes entirely from the antisymmetric part, which is the
  infinitesimal rotation about the body diagonal of the cube (`dipM_eq`, `dipM_rotation`);
* `spin_mixture_purity`: the equal mixture of "spin up along `x`, `y`, `z`" has purity `2/3` —
  the Koide value as the purity of a density matrix.

**A relation without the Koide condition.** `sumino_dipole`: `v₃ - v₁ = s`; hence
`(√m_τ - √m_e)/√(m_e + m_μ + m_τ) = cos χ`. Numerically this ratio is within one standard
deviation of `3/π` (candidate C of the note; registered, not believed).

Nothing here derives `2/9`. Both published values are algebraic; if the lepton angle is exactly
`2/9` its cosine is transcendental (Lindemann), so no polynomial potential can give it.
-/

namespace FHQM
open Complex Matrix ComplexConjugate

/-! ### Sumino's vacuum -/

/-- The smallest eigenvalue of Sumino's vacuum, `Φ⁰ : Φ² : Φ⁸ = 1 : s : x`. -/
noncomputable def sumV1 (s x : ℝ) : ℝ := (√6 + √3 * x - 3 * s) / 6

/-- The middle eigenvalue. -/
noncomputable def sumV2 (x : ℝ) : ℝ := (√6 - 2 * √3 * x) / 6

/-- The largest eigenvalue. -/
noncomputable def sumV3 (s x : ℝ) : ℝ := (√6 + √3 * x + 3 * s) / 6

theorem sqrt_six_eq : (√6 : ℝ) = √2 * √3 := by
  rw [← Real.sqrt_mul (by norm_num)]; norm_num

theorem sumino_unit (s x : ℝ) (h : s ^ 2 + x ^ 2 = 1) :
    sumV1 s x ^ 2 + sumV2 x ^ 2 + sumV3 s x ^ 2 = 1 := by
  have h6 : (√6 : ℝ) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [sumV1, sumV2, sumV3]
  linear_combination (1 / 12 : ℝ) * h6 + (x ^ 2 / 6) * h3 + (1 / 2 : ℝ) * h

theorem sumino_sum (s x : ℝ) : sumV1 s x + sumV2 x + sumV3 s x = √6 / 2 := by
  simp only [sumV1, sumV2, sumV3]; ring

/-- The Koide relation holds for every point of the family. -/
theorem sumino_koide (s x : ℝ) (h : s ^ 2 + x ^ 2 = 1) :
    koideQ (sumV1 s x) (sumV2 x) (sumV3 s x) = 2 / 3 := by
  have h6 : (√6 : ℝ) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  unfold koideQ
  rw [sumino_unit s x h, sumino_sum, div_pow, h6]
  norm_num

/-- The family is the Koide circle: `χ = π/6 - δ`. -/
theorem sumino_brannen (δ : ℝ) :
    √6 * sumV3 (Real.cos (Real.pi / 6 - δ)) (Real.sin (Real.pi / 6 - δ)) = 1 + √2 * Real.cos δ ∧
      √6 * sumV1 (Real.cos (Real.pi / 6 - δ)) (Real.sin (Real.pi / 6 - δ)) =
        1 + √2 * Real.cos (δ + 2 * Real.pi / 3) ∧
      √6 * sumV2 (Real.sin (Real.pi / 6 - δ)) = 1 + √2 * Real.cos (δ + 4 * Real.pi / 3) := by
  have hp : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [sumV1, sumV2, sumV3, Real.cos_sub, Real.sin_sub, Real.cos_add, Real.cos_pi_div_six,
    Real.sin_pi_div_six, cos_two_pi_div_three, sin_two_pi_div_three, cos_four_pi_div_three,
    sin_four_pi_div_three, sqrt_six_eq]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (√3 ^ 2 / 6) * hp
      + (1 / 3 + √2 * Real.cos δ / 3 - √2 * √3 * Real.sin δ / 12) * hq
  · linear_combination (√3 ^ 2 / 6) * hp
      + (1 / 3 - √2 * Real.cos δ / 6 - √2 * √3 * Real.sin δ / 12) * hq
  · linear_combination (√3 ^ 2 / 6) * hp
      + (1 / 3 - √2 * Real.cos δ / 6 + √2 * √3 * Real.sin δ / 6) * hq

/-- The difference of the extreme eigenvalues is the dipole component. -/
theorem sumino_dipole (s x : ℝ) : sumV3 s x - sumV1 s x = s := by
  simp only [sumV1, sumV3]; ring

/-- Sumino's vacuum as a matrix: `u + b·λ₂` on the first two axes, `w` on the third. -/
def suminoPhi (u b w : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![⟨u, 0⟩, ⟨0, -b⟩, 0; ⟨0, b⟩, ⟨u, 0⟩, 0; 0, 0, ⟨w, 0⟩]

theorem suminoPhi_eigen (u b w : ℝ) :
    suminoPhi u b w *ᵥ ![1, I, 0] = (((u + b : ℝ) : ℂ)) • ![1, I, 0] ∧
      suminoPhi u b w *ᵥ ![1, -I, 0] = (((u - b : ℝ) : ℂ)) • ![1, -I, 0] ∧
      suminoPhi u b w *ᵥ ![0, 0, 1] = ((w : ℝ) : ℂ) • ![0, 0, 1] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> apply Complex.ext <;>
    simp [suminoPhi, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem suminoPhi_transpose (u b w : ℝ) : (suminoPhi u b w)ᵀ = suminoPhi u (-b) w := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [suminoPhi]

theorem suminoPhi_conj (u b w : ℝ) : (suminoPhi u b w).map conj = suminoPhi u (-b) w := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [suminoPhi]

theorem suminoPhi_hermitian (u b w : ℝ) : (suminoPhi u b w)ᴴ = suminoPhi u b w := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [suminoPhi, Matrix.conjTranspose_apply]

/-- The potential `tr(Φ Φᵀ Φ* Φ†)` on this matrix. -/
theorem suminoPhi_potential (u b w : ℝ) :
    (suminoPhi u b w * (suminoPhi u b w)ᵀ * (suminoPhi u b w).map conj
        * (suminoPhi u b w)ᴴ).trace = ⟨2 * (u ^ 2 - b ^ 2) ^ 2 + w ^ 4, 0⟩ := by
  rw [suminoPhi_transpose, suminoPhi_conj, suminoPhi_hermitian]
  apply Complex.ext
  · simp [suminoPhi, Matrix.trace_fin_three]; ring
  · simp [suminoPhi, Matrix.trace_fin_three]

theorem sumino_product (s x : ℝ) (h : s ^ 2 + x ^ 2 = 1) :
    sumV1 s x * sumV3 s x = (4 * x ^ 2 + 2 * √2 * x - 1) / 12 := by
  have hp : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [sumV1, sumV3, sqrt_six_eq]
  linear_combination ((√2 + x) ^ 2 / 36) * hq + (1 / 12 : ℝ) * hp - (1 / 4 : ℝ) * h

theorem sumino_middle_sq (x : ℝ) : sumV2 x ^ 2 = (1 - √2 * x) ^ 2 / 6 := by
  have hp : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [sumV2, sqrt_six_eq]
  linear_combination ((√2 - 2 * x) ^ 2 / 36) * hq + ((3 - 6 * x ^ 2) / 36) * hp

/-- The potential restricted to the Koide circle. -/
noncomputable def suminoF (x : ℝ) : ℝ := (8 * x ^ 4 + 8 * x ^ 2 - 4 * √2 * x + 1) / 24

theorem sumino_potential (s x : ℝ) (h : s ^ 2 + x ^ 2 = 1) :
    sumV2 x ^ 4 + 2 * (sumV1 s x * sumV3 s x) ^ 2 = suminoF x := by
  have hp : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h4 : sumV2 x ^ 4 = ((1 - √2 * x) ^ 2 / 6) ^ 2 := by rw [← sumino_middle_sq]; ring
  rw [h4, sumino_product s x h, suminoF]
  linear_combination ((16 * x ^ 2 - 8 * √2 * x ^ 3 + 2 * x ^ 4 * (√2 ^ 2 + 2)) / 72) * hp

/-- The root of `8x³ + 4x - √2 = 0` is the global minimum on the circle. -/
theorem sumino_minimum (x₀ : ℝ) (hx : 8 * x₀ ^ 3 + 4 * x₀ - √2 = 0) (y : ℝ) :
    suminoF x₀ ≤ suminoF y := by
  have key : suminoF y - suminoF x₀ = (y - x₀) ^ 2 * ((y + x₀) ^ 2 + 2 * x₀ ^ 2 + 1) / 3 := by
    simp only [suminoF]; linear_combination ((y - x₀) / 6) * hx
  have : 0 ≤ (y - x₀) ^ 2 * ((y + x₀) ^ 2 + 2 * x₀ ^ 2 + 1) / 3 := by positivity
  linarith

theorem sumino_minimum_unique (x₀ : ℝ) (hx : 8 * x₀ ^ 3 + 4 * x₀ - √2 = 0) (y : ℝ)
    (hy : suminoF y = suminoF x₀) : y = x₀ := by
  have key : suminoF y - suminoF x₀ = (y - x₀) ^ 2 * ((y + x₀) ^ 2 + 2 * x₀ ^ 2 + 1) / 3 := by
    simp only [suminoF]; linear_combination ((y - x₀) / 6) * hx
  have hpos : 0 < (y + x₀) ^ 2 + 2 * x₀ ^ 2 + 1 := by positivity
  have h0 : (y - x₀) ^ 2 * ((y + x₀) ^ 2 + 2 * x₀ ^ 2 + 1) = 0 := by linarith
  have h1 : (y - x₀) ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_right hpos.ne'
  have h2 : y - x₀ = 0 := by simpa using h1
  linarith

theorem sqrt_two_bounds : (1.4142 : ℝ) < √2 ∧ √2 < 1.4143 := by
  constructor
  · rw [show (1.4142 : ℝ) = √(1.4142 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (1.4143 : ℝ) = √(1.4143 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- The value of the paper: `x₀ = 0.2997…`. -/
theorem sumino_root_bounds (x : ℝ) (hx : 8 * x ^ 3 + 4 * x - √2 = 0) :
    0.2997 < x ∧ x < 0.2998 := by
  obtain ⟨hlo, hhi⟩ := sqrt_two_bounds
  constructor
  · by_contra hcon
    have hle : x ≤ 0.2997 := not_lt.mp hcon
    have hpos : 0 ≤ 8 * (x ^ 2 + x * 0.2997 + 0.2997 ^ 2) + 4 := by
      nlinarith [sq_nonneg (x + 0.2997 / 2)]
    have := mul_nonneg (sub_nonneg.mpr hle) hpos
    nlinarith
  · by_contra hcon
    have hle : 0.2998 ≤ x := not_lt.mp hcon
    have hpos : 0 ≤ 8 * (x ^ 2 + x * 0.2998 + 0.2998 ^ 2) + 4 := by
      nlinarith [sq_nonneg (x + 0.2998 / 2)]
    have := mul_nonneg (sub_nonneg.mpr hle) hpos
    nlinarith

/-- The lepton point (`δ = 2/9`) in the same variable: `x = sin(π/6 - 2/9) ≈ 0.2968`. -/
theorem lepton_x_bounds :
    0.2967 < Real.sin (Real.pi / 6 - 2 / 9) ∧ Real.sin (Real.pi / 6 - 2 / 9) < 0.2969 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hlo : (0.3013 : ℝ) < Real.pi / 6 - 2 / 9 := by linarith
  have hhi : Real.pi / 6 - 2 / 9 < (0.3014 : ℝ) := by linarith
  have habs : |Real.pi / 6 - 2 / 9| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hb := Real.sin_bound habs
  rw [abs_le] at hb
  have hpos : 0 < Real.pi / 6 - 2 / 9 := by linarith
  rw [abs_of_pos hpos] at hb
  have h3lo : (0.3013 : ℝ) ^ 3 ≤ (Real.pi / 6 - 2 / 9) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) hlo.le 3
  have h3hi : (Real.pi / 6 - 2 / 9) ^ 3 ≤ (0.3014 : ℝ) ^ 3 :=
    pow_le_pow_left₀ hpos.le hhi.le 3
  have h5hi : (Real.pi / 6 - 2 / 9) ^ 5 ≤ (0.3014 : ℝ) ^ 5 :=
    pow_le_pow_left₀ hpos.le hhi.le 5
  constructor
  · have := hb.1
    norm_num at h3hi h5hi ⊢
    linarith
  · have := hb.2
    norm_num at h3lo h5hi ⊢
    linarith

/-! ### Koide's second relation -/

/-- On the Koide circle `det/(tr)³` depends only on `cos 3δ`. -/
theorem koide_kappa (θ : ℝ) :
    (1 + √2 * Real.cos θ) * (1 + √2 * Real.cos (θ + 2 * Real.pi / 3))
        * (1 + √2 * Real.cos (θ + 4 * Real.pi / 3))
      / ((1 + √2 * Real.cos θ) + (1 + √2 * Real.cos (θ + 2 * Real.pi / 3))
        + (1 + √2 * Real.cos (θ + 4 * Real.pi / 3))) ^ 3
      = (√2 / 2 * Real.cos (3 * θ) - 1 / 2) / 27 := by
  have hsum : (1 + √2 * Real.cos θ) + (1 + √2 * Real.cos (θ + 2 * Real.pi / 3))
      + (1 + √2 * Real.cos (θ + 4 * Real.pi / 3)) = 3 := by
    linear_combination √2 * design_sum θ
  rw [hsum, koide_product]
  norm_num

/-- `det Φ/(tr Φ)³ = 1/486` is the algebraic condition `cos 3δ = 5√2/9`. -/
theorem koide_kappa_iff (θ : ℝ) :
    (√2 / 2 * Real.cos (3 * θ) - 1 / 2) / 27 = 1 / 486 ↔ Real.cos (3 * θ) = 5 * √2 / 9 := by
  have hw : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · intro h
    have h' : √2 * (Real.cos (3 * θ) - 5 * √2 / 9) = 0 := by
      linear_combination 54 * h - (5 / 9 : ℝ) * hw
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact absurd h0 hpos.ne'
    · linarith
  · intro h
    rw [h]
    linear_combination (5 / 486 : ℝ) * hw

/-! ### Two readings of the angle -/

/-- The real symmetric ("quadrupole") part: `P + Pᵀ`. -/
def quadM : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 1; 1, 0, 1; 1, 1, 0]

/-- The imaginary antisymmetric ("dipole") part: `i(P - Pᵀ)`. -/
def dipM : Matrix (Fin 3) (Fin 3) ℂ := !![0, I, -I; -I, 0, I; I, -I, 0]

theorem quadM_transpose : quadMᵀ = quadM := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quadM]

theorem dipM_transpose : dipMᵀ = -dipM := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dipM]

theorem dipM_hermitian : dipMᴴ = dipM := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dipM, Matrix.conjTranspose_apply]

theorem cycP_transpose : cycPᵀ = !![0, 0, 1; 1, 0, 0; 0, 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem quadM_eq : quadM = cycP + cycPᵀ := by
  rw [cycP_transpose]
  ext i j; fin_cases i <;> fin_cases j <;> simp [quadM, cycP]

theorem dipM_eq : dipM = I • (cycP - cycPᵀ) := by
  rw [cycP_transpose]
  ext i j; fin_cases i <;> fin_cases j <;> simp [dipM, cycP]

/-- The antisymmetric part acts as `i · (v × (1,1,1))`: the infinitesimal rotation about the body
diagonal of the cube. -/
theorem dipM_rotation (x y z : ℂ) : dipM *ᵥ ![x, y, z] = I • ![y - z, z - x, x - y] := by
  ext i
  fin_cases i <;> simp [dipM, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- The angle `δ` mixes the real symmetric and the imaginary antisymmetric parts. -/
theorem circ_dipole_quadrupole (δ : ℝ) :
    circ 1 (unbiasedB δ) (conj (unbiasedB δ)) =
      1 + ((√2 / 2 * Real.cos δ : ℝ) : ℂ) • quadM + ((√2 / 2 * Real.sin δ : ℝ) : ℂ) • dipM := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [circ, unbiasedB, quadM, dipM, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_im]

/-- The equal mixture of the three states "spin up along `x`, `y`, `z`" has purity `2/3`. -/
theorem spin_mixture_purity :
    ((1 / 3 : ℂ) • (spinProj (1, 0, 0) + spinProj (0, 1, 0) + spinProj (0, 0, 1))).trace = 1 ∧
      (((1 / 3 : ℂ) • (spinProj (1, 0, 0) + spinProj (0, 1, 0) + spinProj (0, 0, 1))) *
        ((1 / 3 : ℂ) • (spinProj (1, 0, 0) + spinProj (0, 1, 0) + spinProj (0, 0, 1)))).trace
        = 2 / 3 := by
  constructor <;> apply Complex.ext <;>
    simp [spinProj, Matrix.trace_fin_two] <;> norm_num

end FHQM
