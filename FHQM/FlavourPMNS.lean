/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.FlavourCP
import FHQM.FlavourTBM

/-!
# From the fixed column to the CP phase: the sum rules derived

`FlavourCP` quotes the formulas for `cos δ` from the literature. Here they are derived.

`pmns θ₁₂ θ₁₃ θ₂₃ δ` is the lepton mixing matrix in the standard parametrization. Checks of the
definition: `pmns_col1_norm`, `pmns_col2_norm`, `pmns_col3_norm` (columns are normalized) and
`pmns_rows_e_mu` (the first two rows are orthogonal, which ties the sign convention of `δ` in the
second row to the phase of `U_e3`).

* `normSq_add_mul_exp`: `|A + B e^{iδ}|² = A² + B² + 2AB cos δ`;
* `pmns_e1`, `pmns_e2`, `pmns_mu1`, `pmns_tau1`, `pmns_mu2`, `pmns_tau2`: squared moduli of the
  entries of the first two columns;
* `theta12_of_col2`, `theta12_of_col1`: a fixed first entry of the column gives the sum rule for
  `sin²θ₁₂`;
* `mu_tau_col2_iff`, `mu_tau_col1_iff`: equality of the `μ` and `τ` entries of a column is one
  equation for `cos δ`;
* `cosDelta_B1_of_mu_tau`: if `|U_e2|² = a` and `|U_μ2|² = |U_τ2|²` then
  `cos δ = cosDeltaB1 a sin²θ₁₃ sin²θ₂₃` — eq. (3) of arXiv:2511.19408;
* `cosDelta_TM1_of_mu_tau`: if `|U_e1|² = 2/3` and `|U_μ1|² = |U_τ1|²` then
  `cos δ = cosDeltaTM1 sin²θ₁₃ sin²θ₂₃` — eq. (7) of the same paper.

Combined with `FlavourTBM` (`chargeWeight_mu_tau`: a real two-fold axis always gives equal `μ`
and `τ` entries) this closes the chain from the geometry to the phase:

* `cosDelta_of_axis_col2`: second column given by a real axis `n`;
* `cosDelta_TM2_of_cube`: the face axis `(1,0,0)` of the cube;
* `cosDelta_TM1_of_cube`: the edge axis `(0,1,1)` of the cube.

The same holds for any rotation in place of the three-fold one, because its two non-real states
are complex conjugates of each other:

* `real_matrix_conj_eigen`: a real matrix sends the conjugate of an eigenvector to an eigenvector
  with the conjugate eigenvalue;
* `conj_pair_weight`: a real direction has equal weights on a state and on its conjugate;
* `cosDelta_of_conj_pair`: hence the B1 sum rule for any such pattern;
* `cosDelta_golden_of_icosahedron`: the icosahedral case, `|U_e2|² = 1/(2+φ)`.

The angles are taken in the first quadrant, as usual. The electron is the generation on the axis
`(1,1,1)`; which of `μ`, `τ` carries `ω` and which `ω²` does not matter, the two weights are equal.
-/

namespace FHQM

open Complex

/-! ### The standard parametrization -/

/-- `|A + B e^{iδ}|² = A² + B² + 2AB cos δ` for real `A`, `B`. -/
theorem normSq_add_mul_exp (A B δ : ℝ) :
    Complex.normSq ((A : ℂ) + B * Complex.exp (δ * I)) =
      A ^ 2 + B ^ 2 + 2 * A * B * Real.cos δ := by
  rw [Complex.exp_mul_I]
  simp [Complex.normSq_apply, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  linear_combination (B ^ 2) * Real.sin_sq_add_cos_sq δ

/-- The lepton mixing matrix in the standard parametrization. -/
noncomputable def pmns (t12 t13 t23 δ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(Real.cos t12 * Real.cos t13 : ℝ), (Real.sin t12 * Real.cos t13 : ℝ),
      (Real.sin t13 : ℝ) * Complex.exp (-(δ * I));
    ((-(Real.sin t12 * Real.cos t23) : ℝ) : ℂ) +
        ((-(Real.cos t12 * Real.sin t23 * Real.sin t13) : ℝ) : ℂ) * Complex.exp (δ * I),
      ((Real.cos t12 * Real.cos t23 : ℝ) : ℂ) +
        ((-(Real.sin t12 * Real.sin t23 * Real.sin t13) : ℝ) : ℂ) * Complex.exp (δ * I),
      (Real.sin t23 * Real.cos t13 : ℝ);
    ((Real.sin t12 * Real.sin t23 : ℝ) : ℂ) +
        ((-(Real.cos t12 * Real.cos t23 * Real.sin t13) : ℝ) : ℂ) * Complex.exp (δ * I),
      ((-(Real.cos t12 * Real.sin t23) : ℝ) : ℂ) +
        ((-(Real.sin t12 * Real.cos t23 * Real.sin t13) : ℝ) : ℂ) * Complex.exp (δ * I),
      (Real.cos t23 * Real.cos t13 : ℝ)]

theorem pmns_e1 (t12 t13 t23 δ : ℝ) :
    Complex.normSq (pmns t12 t13 t23 δ 0 0) = Real.cos t12 ^ 2 * Real.cos t13 ^ 2 := by
  simp [pmns, Complex.normSq_apply, Complex.cos_ofReal_re]; ring

theorem pmns_e2 (t12 t13 t23 δ : ℝ) :
    Complex.normSq (pmns t12 t13 t23 δ 0 1) = Real.sin t12 ^ 2 * Real.cos t13 ^ 2 := by
  simp [pmns, Complex.normSq_apply, Complex.cos_ofReal_re, Complex.sin_ofReal_re]; ring

theorem pmns_mu1 (t12 t13 t23 δ : ℝ) :
    Complex.normSq (pmns t12 t13 t23 δ 1 0) =
      (Real.sin t12 * Real.cos t23) ^ 2 + (Real.cos t12 * Real.sin t23 * Real.sin t13) ^ 2 +
        2 * (Real.sin t12 * Real.cos t23) * (Real.cos t12 * Real.sin t23 * Real.sin t13) *
          Real.cos δ := by
  have : pmns t12 t13 t23 δ 1 0 = ((-(Real.sin t12 * Real.cos t23) : ℝ) : ℂ) +
        ((-(Real.cos t12 * Real.sin t23 * Real.sin t13) : ℝ) : ℂ) * Complex.exp (δ * I) := by
    simp [pmns]
  rw [this, normSq_add_mul_exp]; ring

theorem pmns_tau1 (t12 t13 t23 δ : ℝ) :
    Complex.normSq (pmns t12 t13 t23 δ 2 0) =
      (Real.sin t12 * Real.sin t23) ^ 2 + (Real.cos t12 * Real.cos t23 * Real.sin t13) ^ 2 -
        2 * (Real.sin t12 * Real.sin t23) * (Real.cos t12 * Real.cos t23 * Real.sin t13) *
          Real.cos δ := by
  have : pmns t12 t13 t23 δ 2 0 = ((Real.sin t12 * Real.sin t23 : ℝ) : ℂ) +
        ((-(Real.cos t12 * Real.cos t23 * Real.sin t13) : ℝ) : ℂ) * Complex.exp (δ * I) := by
    simp [pmns]
  rw [this, normSq_add_mul_exp]; ring

theorem pmns_mu2 (t12 t13 t23 δ : ℝ) :
    Complex.normSq (pmns t12 t13 t23 δ 1 1) =
      (Real.cos t12 * Real.cos t23) ^ 2 + (Real.sin t12 * Real.sin t23 * Real.sin t13) ^ 2 -
        2 * (Real.cos t12 * Real.cos t23) * (Real.sin t12 * Real.sin t23 * Real.sin t13) *
          Real.cos δ := by
  have : pmns t12 t13 t23 δ 1 1 = ((Real.cos t12 * Real.cos t23 : ℝ) : ℂ) +
        ((-(Real.sin t12 * Real.sin t23 * Real.sin t13) : ℝ) : ℂ) * Complex.exp (δ * I) := by
    simp [pmns]
  rw [this, normSq_add_mul_exp]; ring

theorem pmns_tau2 (t12 t13 t23 δ : ℝ) :
    Complex.normSq (pmns t12 t13 t23 δ 2 1) =
      (Real.cos t12 * Real.sin t23) ^ 2 + (Real.sin t12 * Real.cos t23 * Real.sin t13) ^ 2 +
        2 * (Real.cos t12 * Real.sin t23) * (Real.sin t12 * Real.cos t23 * Real.sin t13) *
          Real.cos δ := by
  have : pmns t12 t13 t23 δ 2 1 = ((-(Real.cos t12 * Real.sin t23) : ℝ) : ℂ) +
        ((-(Real.sin t12 * Real.cos t23 * Real.sin t13) : ℝ) : ℂ) * Complex.exp (δ * I) := by
    simp [pmns]
  rw [this, normSq_add_mul_exp]; ring

/-- Columns of the parametrization are normalized (a check of the definition). -/
theorem pmns_col1_norm (t12 t13 t23 δ : ℝ) :
    Complex.normSq (pmns t12 t13 t23 δ 0 0) + Complex.normSq (pmns t12 t13 t23 δ 1 0) +
      Complex.normSq (pmns t12 t13 t23 δ 2 0) = 1 := by
  rw [pmns_e1, pmns_mu1, pmns_tau1]
  have h12 := Real.sin_sq_add_cos_sq t12
  have h13 := Real.sin_sq_add_cos_sq t13
  have h23 := Real.sin_sq_add_cos_sq t23
  linear_combination (Real.sin t12 ^ 2 + Real.cos t12 ^ 2 * Real.sin t13 ^ 2) * h23 +
    (Real.cos t12 ^ 2) * h13 + h12

theorem pmns_col2_norm (t12 t13 t23 δ : ℝ) :
    Complex.normSq (pmns t12 t13 t23 δ 0 1) + Complex.normSq (pmns t12 t13 t23 δ 1 1) +
      Complex.normSq (pmns t12 t13 t23 δ 2 1) = 1 := by
  rw [pmns_e2, pmns_mu2, pmns_tau2]
  have h12 := Real.sin_sq_add_cos_sq t12
  have h13 := Real.sin_sq_add_cos_sq t13
  have h23 := Real.sin_sq_add_cos_sq t23
  linear_combination (Real.cos t12 ^ 2 + Real.sin t12 ^ 2 * Real.sin t13 ^ 2) * h23 +
    (Real.sin t12 ^ 2) * h13 + h12

/-- The electron and muon rows are orthogonal: a check of the phase convention. -/
theorem pmns_rows_e_mu (t12 t13 t23 δ : ℝ) :
    ∑ i, pmns t12 t13 t23 δ 0 i * (starRingEnd ℂ) (pmns t12 t13 t23 δ 1 i) = 0 := by
  have hE : (starRingEnd ℂ) (Complex.exp (δ * I)) = Complex.exp (-(δ * I)) := by
    rw [← Complex.exp_conj]; simp
  have cs (t : ℝ) : (starRingEnd ℂ) (Complex.sin t) = Complex.sin t := by
    rw [← Complex.ofReal_sin, Complex.conj_ofReal]
  have cc (t : ℝ) : (starRingEnd ℂ) (Complex.cos t) = Complex.cos t := by
    rw [← Complex.ofReal_cos, Complex.conj_ofReal]
  have h12 := Complex.sin_sq_add_cos_sq (t12 : ℂ)
  simp [pmns, Fin.sum_univ_three, hE, cs, cc]
  linear_combination (-(Complex.cos t13) * Complex.sin t23 * Complex.sin t13 *
    Complex.exp (-(δ * I))) * h12

/-- The third column is normalized. -/
theorem pmns_col3_norm (t12 t13 t23 δ : ℝ) :
    Complex.normSq (pmns t12 t13 t23 δ 0 2) + Complex.normSq (pmns t12 t13 t23 δ 1 2) +
      Complex.normSq (pmns t12 t13 t23 δ 2 2) = 1 := by
  have h0 : Complex.normSq (pmns t12 t13 t23 δ 0 2) = Real.sin t13 ^ 2 := by
    have : pmns t12 t13 t23 δ 0 2 = (Real.sin t13 : ℝ) * Complex.exp (-(δ * I)) := by simp [pmns]
    have hδ : -((δ : ℂ) * I) = ((-δ : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.normSq_mul, Complex.normSq_ofReal, hδ,
      Complex.normSq_eq_norm_sq (Complex.exp _), Complex.norm_exp_ofReal_mul_I]
    ring
  have h1 : Complex.normSq (pmns t12 t13 t23 δ 1 2) = (Real.sin t23 * Real.cos t13) ^ 2 := by
    simp [pmns, Complex.normSq_apply, Complex.cos_ofReal_re, Complex.sin_ofReal_re]; ring
  have h2 : Complex.normSq (pmns t12 t13 t23 δ 2 2) = (Real.cos t23 * Real.cos t13) ^ 2 := by
    simp [pmns, Complex.normSq_apply, Complex.cos_ofReal_re]; ring
  rw [h0, h1, h2]
  linear_combination (Real.cos t13 ^ 2) * Real.sin_sq_add_cos_sq t23 + Real.sin_sq_add_cos_sq t13

/-! ### Equal `μ` and `τ` entries and the phase -/

/-- In the second column, `|U_μ2|² = |U_τ2|²` is one equation for `cos δ`. -/
theorem mu_tau_col2_iff (t12 t13 t23 δ : ℝ) :
    Complex.normSq (pmns t12 t13 t23 δ 1 1) = Complex.normSq (pmns t12 t13 t23 δ 2 1) ↔
      4 * Real.cos t12 * Real.sin t12 * Real.cos t23 * Real.sin t23 * Real.sin t13 * Real.cos δ =
        (Real.cos t23 ^ 2 - Real.sin t23 ^ 2) *
          (Real.cos t12 ^ 2 - Real.sin t12 ^ 2 * Real.sin t13 ^ 2) := by
  rw [pmns_mu2, pmns_tau2]
  constructor <;> intro h <;> linear_combination (-1 : ℝ) * h

/-- In the first column, `|U_μ1|² = |U_τ1|²` is one equation for `cos δ`. -/
theorem mu_tau_col1_iff (t12 t13 t23 δ : ℝ) :
    Complex.normSq (pmns t12 t13 t23 δ 1 0) = Complex.normSq (pmns t12 t13 t23 δ 2 0) ↔
      4 * Real.sin t12 * Real.cos t12 * Real.sin t23 * Real.cos t23 * Real.sin t13 * Real.cos δ =
        (Real.sin t23 ^ 2 - Real.cos t23 ^ 2) *
          (Real.sin t12 ^ 2 - Real.cos t12 ^ 2 * Real.sin t13 ^ 2) := by
  rw [pmns_mu1, pmns_tau1]
  constructor <;> intro h <;> linear_combination h

theorem sin_cos_pos {t : ℝ} (h : t ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 < Real.sin t ∧ 0 < Real.cos t :=
  ⟨Real.sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2, Real.pi_pos]),
    Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1, Real.pi_pos], h.2⟩⟩

/-- Pattern B1 derived: if the second column has `|U_e2|² = a` and equal `μ` and `τ` entries, then
`cos δ` is given by the sum rule `cosDeltaB1`. -/
theorem cosDelta_B1_of_mu_tau {t12 t13 t23 δ a : ℝ}
    (h12 : t12 ∈ Set.Ioo 0 (Real.pi / 2)) (h13 : t13 ∈ Set.Ioo 0 (Real.pi / 2))
    (h23 : t23 ∈ Set.Ioo 0 (Real.pi / 2))
    (ha : Complex.normSq (pmns t12 t13 t23 δ 0 1) = a)
    (hμτ : Complex.normSq (pmns t12 t13 t23 δ 1 1) = Complex.normSq (pmns t12 t13 t23 δ 2 1)) :
    Real.cos δ = cosDeltaB1 a (Real.sin t13 ^ 2) (Real.sin t23 ^ 2) := by
  have key := (mu_tau_col2_iff t12 t13 t23 δ).mp hμτ
  rw [pmns_e2] at ha
  subst ha
  obtain ⟨s12, c12⟩ := sin_cos_pos h12
  obtain ⟨s13, c13⟩ := sin_cos_pos h13
  obtain ⟨s23, c23⟩ := sin_cos_pos h23
  have e12 := Real.sin_sq_add_cos_sq t12
  have e13 := Real.sin_sq_add_cos_sq t13
  have e23 := Real.sin_sq_add_cos_sq t23
  have r1 : √(Real.sin t23 ^ 2 * (1 - Real.sin t23 ^ 2) * Real.sin t13 ^ 2) =
      Real.sin t23 * Real.cos t23 * Real.sin t13 := by
    rw [show Real.sin t23 ^ 2 * (1 - Real.sin t23 ^ 2) * Real.sin t13 ^ 2 =
        (Real.sin t23 * Real.cos t23 * Real.sin t13) ^ 2 by
      linear_combination (-(Real.sin t23 ^ 2 * Real.sin t13 ^ 2)) * e23]
    exact Real.sqrt_sq (by positivity)
  have r2 : √(Real.sin t12 ^ 2 * Real.cos t13 ^ 2 *
      ((1 - Real.sin t13 ^ 2) - Real.sin t12 ^ 2 * Real.cos t13 ^ 2)) =
      Real.sin t12 * Real.cos t12 * Real.cos t13 ^ 2 := by
    rw [show Real.sin t12 ^ 2 * Real.cos t13 ^ 2 *
        ((1 - Real.sin t13 ^ 2) - Real.sin t12 ^ 2 * Real.cos t13 ^ 2) =
        (Real.sin t12 * Real.cos t12 * Real.cos t13 ^ 2) ^ 2 by
      linear_combination (-(Real.sin t12 ^ 2 * Real.cos t13 ^ 2)) * e13 +
        (-(Real.sin t12 ^ 2 * Real.cos t13 ^ 2 * Real.cos t13 ^ 2)) * e12]
    exact Real.sqrt_sq (by positivity)
  rw [cosDeltaB1, r1, r2, eq_div_iff (by positivity)]
  linear_combination (Real.cos t13 ^ 2 / 2) * key +
    (Real.cos t13 ^ 2 / 2 * (Real.cos t23 ^ 2 - Real.sin t23 ^ 2)) * e12 +
    (Real.cos t13 ^ 2 / 2 * (1 - Real.sin t12 ^ 2 - Real.sin t12 ^ 2 * Real.sin t13 ^ 2)) * e23 +
    (1 / 2 - Real.sin t23 ^ 2) * e13

/-- TM1 derived: if the first column is `|U_e1|² = 2/3` with equal `μ` and `τ` entries, then
`cos δ` is given by `cosDeltaTM1`. -/
theorem cosDelta_TM1_of_mu_tau {t12 t13 t23 δ : ℝ}
    (h12 : t12 ∈ Set.Ioo 0 (Real.pi / 2)) (h13 : t13 ∈ Set.Ioo 0 (Real.pi / 2))
    (h23 : t23 ∈ Set.Ioo 0 (Real.pi / 2))
    (hb : Complex.normSq (pmns t12 t13 t23 δ 0 0) = 2 / 3)
    (hμτ : Complex.normSq (pmns t12 t13 t23 δ 1 0) = Complex.normSq (pmns t12 t13 t23 δ 2 0)) :
    Real.cos δ = cosDeltaTM1 (Real.sin t13 ^ 2) (Real.sin t23 ^ 2) := by
  have key := (mu_tau_col1_iff t12 t13 t23 δ).mp hμτ
  rw [pmns_e1] at hb
  obtain ⟨s12, c12⟩ := sin_cos_pos h12
  obtain ⟨s13, c13⟩ := sin_cos_pos h13
  obtain ⟨s23, c23⟩ := sin_cos_pos h23
  have e12 := Real.sin_sq_add_cos_sq t12
  have e13 := Real.sin_sq_add_cos_sq t13
  have e23 := Real.sin_sq_add_cos_sq t23
  have r1 : √(Real.sin t23 ^ 2 * (1 - Real.sin t23 ^ 2) * Real.sin t13 ^ 2) =
      Real.sin t23 * Real.cos t23 * Real.sin t13 := by
    rw [show Real.sin t23 ^ 2 * (1 - Real.sin t23 ^ 2) * Real.sin t13 ^ 2 =
        (Real.sin t23 * Real.cos t23 * Real.sin t13) ^ 2 by
      linear_combination (-(Real.sin t23 ^ 2 * Real.sin t13 ^ 2)) * e23]
    exact Real.sqrt_sq (by positivity)
  have r2 : √((1 - 1 / 6) * (1 - 1 / 5) *
      ((1 - Real.sin t13 ^ 2) - (1 - 1 / 6) * (1 - 1 / 5))) =
      Real.sin t12 * Real.cos t12 * Real.cos t13 ^ 2 := by
    rw [show (1 - 1 / 6 : ℝ) * (1 - 1 / 5) *
        ((1 - Real.sin t13 ^ 2) - (1 - 1 / 6) * (1 - 1 / 5)) =
        (Real.sin t12 * Real.cos t12 * Real.cos t13 ^ 2) ^ 2 by
      linear_combination (-2 / 3 : ℝ) * e13 + (-2 / 3 * Real.cos t13 ^ 2) * e12 +
        (2 / 3 - Real.sin t12 ^ 2 * Real.cos t13 ^ 2) * hb]
    exact Real.sqrt_sq (by positivity)
  rw [cosDeltaTM1, r1, r2, eq_div_iff (by positivity)]
  linear_combination (Real.cos t13 ^ 2 / 2) * key -
    (Real.cos t13 ^ 2 / 2 * (Real.cos t23 ^ 2 - Real.sin t23 ^ 2)) * e12 -
    (Real.cos t13 ^ 2 / 2 * (1 - Real.cos t12 ^ 2 - Real.cos t12 ^ 2 * Real.sin t13 ^ 2)) * e23 -
    (1 / 2 - Real.sin t23 ^ 2) * e13 -
    ((1 - Real.sin t13 ^ 2) / 2 - (1 - Real.sin t23 ^ 2) + Real.sin t13 ^ 2 * Real.sin t23 ^ 2) * hb


/-! ### The sum rules for `sin²θ₁₂` -/

/-- A fixed first entry `a` of the second column gives `sin²θ₁₂ = a / (1 - sin²θ₁₃)`. -/
theorem theta12_of_col2 {t12 t13 t23 δ a : ℝ} (h13 : t13 ∈ Set.Ioo 0 (Real.pi / 2))
    (ha : Complex.normSq (pmns t12 t13 t23 δ 0 1) = a) :
    Real.sin t12 ^ 2 = a / (1 - Real.sin t13 ^ 2) := by
  rw [pmns_e2] at ha
  have hc := (sin_cos_pos h13).2
  rw [← Real.cos_sq' t13, eq_div_iff (by positivity), ha]

/-- A fixed first entry `b` of the first column gives `sin²θ₁₂ = 1 - b / (1 - sin²θ₁₃)`. -/
theorem theta12_of_col1 {t12 t13 t23 δ b : ℝ} (h13 : t13 ∈ Set.Ioo 0 (Real.pi / 2))
    (hb : Complex.normSq (pmns t12 t13 t23 δ 0 0) = b) :
    Real.sin t12 ^ 2 = 1 - b / (1 - Real.sin t13 ^ 2) := by
  rw [pmns_e1] at hb
  have hc := (sin_cos_pos h13).2
  have h : Real.cos t12 ^ 2 = b / (1 - Real.sin t13 ^ 2) := by
    rw [← Real.cos_sq' t13, eq_div_iff (by positivity), hb]
  rw [← h, Real.cos_sq' t12]; ring

/-! ### From the geometry to the phase -/

/-- If the second column is given by a real direction `n` seen from the three generations of the
three-fold rotation, `cos δ` follows. -/
theorem cosDelta_of_axis_col2 {t12 t13 t23 δ : ℝ} (n : ℝ × ℝ × ℝ)
    (hn : n.1 ^ 2 + n.2.1 ^ 2 + n.2.2 ^ 2 ≠ 0)
    (h12 : t12 ∈ Set.Ioo 0 (Real.pi / 2)) (h13 : t13 ∈ Set.Ioo 0 (Real.pi / 2))
    (h23 : t23 ∈ Set.Ioo 0 (Real.pi / 2))
    (he : Complex.normSq (pmns t12 t13 t23 δ 0 1) = chargeWeight 1 n)
    (hμ : Complex.normSq (pmns t12 t13 t23 δ 1 1) = chargeWeight omega n)
    (hτ : Complex.normSq (pmns t12 t13 t23 δ 2 1) = chargeWeight (omega ^ 2) n) :
    Real.cos δ = cosDeltaB1 (chargeWeight 1 n) (Real.sin t13 ^ 2) (Real.sin t23 ^ 2) :=
  cosDelta_B1_of_mu_tau h12 h13 h23 he (by rw [hμ, hτ, chargeWeight_mu_tau n hn])

/-- The face axis `(1,0,0)` of the cube (pattern TM2): `sin²θ₁₂ = (1/3)/(1 - sin²θ₁₃)` and
`cos δ = cosDeltaB1 (1/3) …`. -/
theorem cosDelta_TM2_of_cube {t12 t13 t23 δ : ℝ}
    (h12 : t12 ∈ Set.Ioo 0 (Real.pi / 2)) (h13 : t13 ∈ Set.Ioo 0 (Real.pi / 2))
    (h23 : t23 ∈ Set.Ioo 0 (Real.pi / 2))
    (he : Complex.normSq (pmns t12 t13 t23 δ 0 1) = chargeWeight 1 (1, 0, 0))
    (hμ : Complex.normSq (pmns t12 t13 t23 δ 1 1) = chargeWeight omega (1, 0, 0))
    (hτ : Complex.normSq (pmns t12 t13 t23 δ 2 1) = chargeWeight (omega ^ 2) (1, 0, 0)) :
    Real.sin t12 ^ 2 = 1 / 3 / (1 - Real.sin t13 ^ 2) ∧
      Real.cos δ = cosDeltaB1 (1 / 3) (Real.sin t13 ^ 2) (Real.sin t23 ^ 2) := by
  have h := cosDelta_of_axis_col2 (1, 0, 0) (by norm_num) h12 h13 h23 he hμ hτ
  rw [tbm_column_two.1] at h he
  exact ⟨theta12_of_col2 h13 he, h⟩

/-- The edge axis `(0,1,1)` of the cube (pattern TM1): `sin²θ₁₂ = 1 - (2/3)/(1 - sin²θ₁₃)` and
`cos δ = cosDeltaTM1 …`. -/
theorem cosDelta_TM1_of_cube {t12 t13 t23 δ : ℝ}
    (h12 : t12 ∈ Set.Ioo 0 (Real.pi / 2)) (h13 : t13 ∈ Set.Ioo 0 (Real.pi / 2))
    (h23 : t23 ∈ Set.Ioo 0 (Real.pi / 2))
    (he : Complex.normSq (pmns t12 t13 t23 δ 0 0) = chargeWeight 1 (0, 1, 1))
    (hμ : Complex.normSq (pmns t12 t13 t23 δ 1 0) = chargeWeight omega (0, 1, 1))
    (hτ : Complex.normSq (pmns t12 t13 t23 δ 2 0) = chargeWeight (omega ^ 2) (0, 1, 1)) :
    Real.sin t12 ^ 2 = 1 - 2 / 3 / (1 - Real.sin t13 ^ 2) ∧
      Real.cos δ = cosDeltaTM1 (Real.sin t13 ^ 2) (Real.sin t23 ^ 2) := by
  rw [tbm_column_one.1] at he
  rw [tbm_column_one.2.1] at hμ
  rw [tbm_column_one.2.2] at hτ
  exact ⟨theta12_of_col1 h13 he, cosDelta_TM1_of_mu_tau h12 h13 h23 he (by rw [hμ, hτ])⟩

/-! ### Any rotation: the conjugate pair -/

/-- For a real direction `n`, a state `e` and its complex conjugate get the same weight. -/
theorem conj_pair_weight (e : Fin 3 → ℂ) (n : Fin 3 → ℝ) :
    Complex.normSq (∑ i, (starRingEnd ℂ) (e i) * (n i : ℂ)) =
      Complex.normSq (∑ i, e i * (n i : ℂ)) := by
  have h : ∑ i, (starRingEnd ℂ) (e i) * (n i : ℂ) = (starRingEnd ℂ) (∑ i, e i * (n i : ℂ)) := by
    simp [map_sum]
  rw [h, Complex.normSq_conj]

/-- A real matrix sends the conjugate of an eigenvector to an eigenvector with the conjugate
eigenvalue: the two non-real states of a rotation form a complex-conjugate pair. -/
theorem real_matrix_conj_eigen (M : Matrix (Fin 3) (Fin 3) ℝ) (e : Fin 3 → ℂ) (c : ℂ)
    (h : ∀ i, ∑ j, (M i j : ℂ) * e j = c * e i) (i : Fin 3) :
    ∑ j, (M i j : ℂ) * (starRingEnd ℂ) (e j) = (starRingEnd ℂ) c * (starRingEnd ℂ) (e i) := by
  have := congrArg (starRingEnd ℂ) (h i)
  simpa [map_sum] using this

/-- General form of the B1 sum rule: the charged leptons are the axis state and a
complex-conjugate pair `e`, `conj e` of any rotation, the neutrino state is a real direction `n`
(`N` is the common normalization). -/
theorem cosDelta_of_conj_pair {t12 t13 t23 δ a N : ℝ} (e : Fin 3 → ℂ) (n : Fin 3 → ℝ)
    (h12 : t12 ∈ Set.Ioo 0 (Real.pi / 2)) (h13 : t13 ∈ Set.Ioo 0 (Real.pi / 2))
    (h23 : t23 ∈ Set.Ioo 0 (Real.pi / 2))
    (he : Complex.normSq (pmns t12 t13 t23 δ 0 1) = a)
    (hμ : Complex.normSq (pmns t12 t13 t23 δ 1 1) =
      N * Complex.normSq (∑ i, e i * (n i : ℂ)))
    (hτ : Complex.normSq (pmns t12 t13 t23 δ 2 1) =
      N * Complex.normSq (∑ i, (starRingEnd ℂ) (e i) * (n i : ℂ))) :
    Real.sin t12 ^ 2 = a / (1 - Real.sin t13 ^ 2) ∧
      Real.cos δ = cosDeltaB1 a (Real.sin t13 ^ 2) (Real.sin t23 ^ 2) :=
  ⟨theta12_of_col2 h13 he,
    cosDelta_B1_of_mu_tau h12 h13 h23 he (by rw [hμ, hτ, conj_pair_weight])⟩

/-- The icosahedral (golden ratio) pattern: five-fold axis `(0,1,φ)`, two-fold axis `(0,1,0)`,
`|U_e2|² = 1/(2+φ)`. -/
theorem cosDelta_golden_of_icosahedron {t12 t13 t23 δ N : ℝ} (e : Fin 3 → ℂ) (n : Fin 3 → ℝ)
    (h12 : t12 ∈ Set.Ioo 0 (Real.pi / 2)) (h13 : t13 ∈ Set.Ioo 0 (Real.pi / 2))
    (h23 : t23 ∈ Set.Ioo 0 (Real.pi / 2))
    (he : Complex.normSq (pmns t12 t13 t23 δ 0 1) =
      ((0 : ℝ) * 0 + 1 * 1 + phi * 0) ^ 2 / ((0 ^ 2 + 1 ^ 2 + phi ^ 2) * (0 ^ 2 + 1 ^ 2 + 0 ^ 2)))
    (hμ : Complex.normSq (pmns t12 t13 t23 δ 1 1) =
      N * Complex.normSq (∑ i, e i * (n i : ℂ)))
    (hτ : Complex.normSq (pmns t12 t13 t23 δ 2 1) =
      N * Complex.normSq (∑ i, (starRingEnd ℂ) (e i) * (n i : ℂ))) :
    Real.sin t12 ^ 2 = 1 / (2 + phi) / (1 - Real.sin t13 ^ 2) ∧
      Real.cos δ = cosDeltaB1 (1 / (2 + phi)) (Real.sin t13 ^ 2) (Real.sin t23 ^ 2) := by
  rw [ico_cos_sq_y] at he
  exact cosDelta_of_conj_pair e n h12 h13 h23 he hμ hτ


end FHQM
