/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.KoideTriality
import FHQM.KoideDesign

/-!
# Three axes of the cube for spin ½: Koide's `√2` and the angle `π/12`

Take a spin ½ and the three states "spin up along `x`", "along `y`", "along `z`" — the three
four-fold axes of the cube. C. Brannen (*Spin path integrals and generations*, Found. Phys. 40
(2010) 1681, arXiv:1006.3114) observed that sums over paths through these three projectors lead to
circulant matrices with entries `e^{iπ/12}/√2` and eigenvalues `1 + √2 cos(π/12 + 2πk/3)`: the
`√2` of the Koide relation, with the angle `π/12` in place of the lepton angle `2/9`.

This file proves the part of that observation which is exact, in the language of this repository:
the matrix in question is the **Gram matrix** (matrix of overlaps) of the three states.

**Projectors.**
* `spinProj n = (1 + n·σ)/2`; `spinProj_trace`, `spinProj_idem`;
* `spinProj_overlap`: `tr(Pₘ Pₙ) = (1 + m·n)/2` — for perpendicular axes the transition
  probability is `1/2` (`cube_axes_unbiased`: the three bases are mutually unbiased);
* `spinProj_triple`: `tr(Pₗ Pₘ Pₙ) = (1 + l·m + m·n + n·l + i·det[l,m,n])/4`;
* `octant_phase`, `octant_phase_parity`: for the axes `(±x, ±y, ±z)` this is `(1 ± i)/4`, modulus
  `(1/√2)³` and phase `±π/4` (half the solid angle of an octant); the sign is `parity3` of the
  corresponding cube vertex, i.e. it tells to which of the two tetrahedra of the star tetrahedron
  the vertex belongs.

**The Gram matrix.**
* `spinEta = e^{iπ/12}/√2` (`spinEta_polar`), `spinEta_normSq : |η|² = 1/2`,
  `spinEta_cube : η³ = (1 + i)/4`;
* `spinKets`: the three states (with phases that make the picture three-fold symmetric);
  `spinKets_gram`: their Gram matrix is the Hermitian circulant `circ 1 η η̄`;
  `spinKets_frame`: the sum of the three projectors is `P_z + P_x + P_y`;
* `spinKets_dependent`: `|z⟩ + ω|x⟩ + ω²|y⟩ = 0` — three vectors in a two-dimensional space are
  linearly dependent;
* `spin_gram_spectrum`: the eigenvalues are `(3+√3)/2`, `0`, `(3-√3)/2` on the three generation
  states of `KoideTriality`; `spin_gram_koide`: they satisfy `Q = 2/3` exactly.

So for the Gram matrix of three "perpendicular" spin-½ states the Koide relation holds exactly, and
the lightest eigenvalue is exactly zero: this is the point `θ = π/12` of the Koide circle
(`koide_massless_point`). In general:
* `gram_koide_iff`: for any Hermitian matrix with unit diagonal, `3 tr G² = 2 (tr G)²` (the Koide
  relation for its eigenvalues) holds iff the three transition probabilities add up to `3/2`,
  i.e. their mean is `1/2`;
* `unbiased_det`, `unbiased_det_angle`: with all three probabilities `1/2` the determinant is
  `(√2/2)·cos Φ - 1/2`, where `Φ` is the phase of the loop `⟨1|2⟩⟨2|3⟩⟨3|1⟩` (the flux of
  `KoideFlux`); `unbiased_singular_iff`: it vanishes iff `cos Φ = √2/2`;
* `lepton_flux_inside`: for the lepton value `Φ = 3·(2/9) = 2/3` the determinant is positive —
  the three states are linearly independent, so they do not fit into the two-dimensional space
  of a spin ½, and the electron is massive.

**The massless point and the angle of 15°.**
* `tan_pi_div_twelve : tan(π/12) = 2 - √3`; `massless_ratio_tan`: at the massless point
  `√(m₂/m₃) = tan 15°`; `massless_mass_ratio`: `m₂/m₃ = (2-√3)/(2+√3)` — the relation of
  Harari, Haut and Weyers (Phys. Lett. B 78 (1978) 459), whose model has a massless lightest quark
  and a mixing angle of `15°`;
* `massless_weights`: the two non-zero weights are `(1 ± 1/√3)/2 = cos²(β/2), sin²(β/2)` for the
  angle `β` between a face axis and the body diagonal of the cube (`cos β = 1/√3`).

**A cube root in the mixing matrix.**
* `xRot θ = exp(-iθσₓ)`, `xRot_mul`, `xRot_cube : xRot(π/12)³ = xRot(π/4)`, `xRot_quarter_axes`:
  `xRot(π/4)` carries the axis `z` to the axis `-y`. The pattern TM1 with `θ = π/12` and maximal
  phase (S. Zhou 2012, R. Krishnan 2019) multiplies the tribimaximal matrix by `xRot(π/12)`; as a
  matrix it is the cube root of the quarter-turn between two axes of the cube. (An identity of
  forms: in the mixing matrix the block acts on flavour states, not on a spin.)

What is *not* derived here or in the cited paper: the lepton angle `2/9`; the identification of
the Gram matrix with a mass matrix is an assumption.
-/

namespace FHQM
open Complex Matrix ComplexConjugate

/-! ### Projectors -/

/-- The projector on "spin up along `n`" for a spin ½: `(1 + n·σ)/2`. -/
noncomputable def spinProj (n : ℝ × ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨(1 + n.2.2) / 2, 0⟩, ⟨n.1 / 2, -(n.2.1 / 2)⟩; ⟨n.1 / 2, n.2.1 / 2⟩, ⟨(1 - n.2.2) / 2, 0⟩]

theorem spinProj_trace (n : ℝ × ℝ × ℝ) : (spinProj n).trace = 1 := by
  apply Complex.ext
  · simp [spinProj, Matrix.trace_fin_two]; ring
  · simp [spinProj, Matrix.trace_fin_two]

theorem spinProj_idem (n : ℝ × ℝ × ℝ) (h : n.1 ^ 2 + n.2.1 ^ 2 + n.2.2 ^ 2 = 1) :
    spinProj n * spinProj n = spinProj n := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [spinProj, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | ring1 | linear_combination (1 / 4 : ℝ) * h

/-- The transition probability between spin up along `m` and spin up along `n`. -/
theorem spinProj_overlap (m n : ℝ × ℝ × ℝ) :
    (spinProj m * spinProj n).trace =
      (((1 + (m.1 * n.1 + m.2.1 * n.2.1 + m.2.2 * n.2.2)) / 2 : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [spinProj, Matrix.trace_fin_two] <;> ring

/-- The three axes of the cube: all transition probabilities are `1/2`. -/
theorem cube_axes_unbiased :
    (spinProj (1, 0, 0) * spinProj (0, 1, 0)).trace = 1 / 2 ∧
      (spinProj (0, 1, 0) * spinProj (0, 0, 1)).trace = 1 / 2 ∧
      (spinProj (0, 0, 1) * spinProj (1, 0, 0)).trace = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [spinProj_overlap] <;> norm_num

/-- The loop through three states: the real part is made of the pairwise overlaps, the imaginary
part is the oriented volume of the three directions. -/
theorem spinProj_triple (l m n : ℝ × ℝ × ℝ) :
    (spinProj l * spinProj m * spinProj n).trace =
      ⟨(1 + (l.1 * m.1 + l.2.1 * m.2.1 + l.2.2 * m.2.2) + (m.1 * n.1 + m.2.1 * n.2.1 + m.2.2 * n.2.2)
          + (n.1 * l.1 + n.2.1 * l.2.1 + n.2.2 * l.2.2)) / 4,
        (l.1 * (m.2.1 * n.2.2 - m.2.2 * n.2.1) + l.2.1 * (m.2.2 * n.1 - m.1 * n.2.2)
          + l.2.2 * (m.1 * n.2.1 - m.2.1 * n.1)) / 4⟩ := by
  apply Complex.ext <;> simp [spinProj, Matrix.trace_fin_two] <;> ring

/-- The loop around an octant: `(1 ± i)/4`. -/
theorem octant_phase (s₁ s₂ s₃ : ℝ) :
    (spinProj (s₁, 0, 0) * spinProj (0, s₂, 0) * spinProj (0, 0, s₃)).trace =
      ⟨1 / 4, s₁ * s₂ * s₃ / 4⟩ := by
  rw [spinProj_triple]
  apply Complex.ext
  · simp
  · simp; ring

/-- The sign of the phase is the tetrahedron of the star to which the cube vertex belongs. -/
theorem octant_phase_parity (v : ℝ × ℝ × ℝ) :
    (spinProj (v.1, 0, 0) * spinProj (0, v.2.1, 0) * spinProj (0, 0, v.2.2)).trace =
      ⟨1 / 4, parity3 v / 4⟩ := by
  rw [octant_phase]; rfl

/-! ### The Gram matrix of the three states -/

/-- `η = e^{iπ/12}/√2`. -/
noncomputable def spinEta : ℂ := ⟨(√3 + 1) / 4, (√3 - 1) / 4⟩

theorem spinEta_polar :
    spinEta = ⟨Real.cos (Real.pi / 12) / √2, Real.sin (Real.pi / 12) / √2⟩ := by
  have h2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [cos_pi_div_twelve, sin_pi_div_twelve]
  apply Complex.ext
  · simp only [spinEta]; field_simp; ring
  · simp only [spinEta]; field_simp

theorem spinEta_normSq : Complex.normSq spinEta = 1 / 2 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [Complex.normSq_mk, spinEta]
  linear_combination (1 / 8 : ℝ) * h3

theorem spinEta_conj_mul : conj spinEta * spinEta = 1 / 2 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [spinEta] <;>
    first | ring1 | linear_combination (1 / 8 : ℝ) * h3

/-- `η̄² (1 + i) = η`. -/
theorem spinEta_key : conj spinEta * conj spinEta * (1 + I) = spinEta := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp [spinEta]; linear_combination (1 / 8 : ℝ) * h3
  · simp [spinEta]; linear_combination (-1 / 8 : ℝ) * h3

/-- `η² (1 - i) = η̄`. -/
theorem spinEta_key' : spinEta * spinEta * (1 - I) = conj spinEta := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [spinEta] <;> linear_combination (1 / 8 : ℝ) * h3

/-- The cube of `η` is the loop around the octant: modulus `(1/√2)³`, phase `π/4`. -/
theorem spinEta_cube : spinEta ^ 3 = ⟨1 / 4, 1 / 4⟩ := by
  have h : spinEta ^ 3 = (1 + I) / 4 := by
    linear_combination (-spinEta ^ 2) * spinEta_key
      + (1 + I) * (conj spinEta * spinEta + 1 / 2) * spinEta_conj_mul
  rw [h]
  apply Complex.ext <;> simp

/-- The three states "up along `z`", "up along `x`", "up along `y`" as columns, with phases
`1`, `e^{iπ/12}`, `e^{-iπ/12}`. -/
noncomputable def spinKets : Matrix (Fin 2) (Fin 3) ℂ :=
  !![1, spinEta, conj spinEta; 0, spinEta, I * conj spinEta]

/-- The matrix of overlaps of the three states is a Hermitian circulant with `|b|² = a²/2`. -/
theorem spinKets_gram : spinKetsᴴ * spinKets = circ 1 spinEta (conj spinEta) := by
  have h1 := spinEta_conj_mul
  have h2 := spinEta_key
  have h3 := spinEta_key'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinKets, circ, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  · linear_combination 2 * h1
  · linear_combination h2
  · linear_combination h3
  · linear_combination 2 * h1 - spinEta * conj spinEta * Complex.I_sq

/-- The sum of the three projectors. -/
theorem spinKets_frame :
    spinKets * spinKetsᴴ = spinProj (0, 0, 1) + spinProj (1, 0, 0) + spinProj (0, 1, 0) := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [spinKets, spinProj, spinEta, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_three] <;>
    (first
      | ring1
      | linear_combination (1 / 4 : ℝ) * h3
      | linear_combination (1 / 8 : ℝ) * h3
      | linear_combination (-1 / 8 : ℝ) * h3)

/-- Three vectors in a two-dimensional space: `|z⟩ + ω|x⟩ + ω²|y⟩ = 0`. -/
theorem spinKets_dependent : spinKets *ᵥ ![1, omega, omega ^ 2] = 0 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [omega_sq_eq]
  ext i
  fin_cases i <;> apply Complex.ext <;>
    simp [spinKets, spinEta, omega, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    (first
      | ring1
      | linear_combination (1 / 4 : ℝ) * h3
      | linear_combination (-1 / 4 : ℝ) * h3)

/-- The spectrum of the Gram matrix on the three generation states. -/
theorem spin_gram_spectrum :
    circ 1 spinEta (conj spinEta) *ᵥ ![1, 1, 1 ^ 2] = (((3 + √3) / 2 : ℝ) : ℂ) • ![1, 1, 1 ^ 2] ∧
      circ 1 spinEta (conj spinEta) *ᵥ ![1, omega, omega ^ 2] = 0 ∧
      circ 1 spinEta (conj spinEta) *ᵥ ![1, omega ^ 2, (omega ^ 2) ^ 2] =
        (((3 - √3) / 2 : ℝ) : ℂ) • ![1, omega ^ 2, (omega ^ 2) ^ 2] := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e1 : (1 : ℂ) + spinEta * 1 + conj spinEta * 1 ^ 2 = (((3 + √3) / 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [spinEta]; ring
    · simp [spinEta]
  have e2 : (1 : ℂ) + spinEta * omega + conj spinEta * omega ^ 2 = 0 := by
    rw [omega_sq_eq]
    apply Complex.ext <;> simp [spinEta, omega] <;>
      (first
        | ring1
        | linear_combination (1 / 4 : ℝ) * h3
        | linear_combination (-1 / 4 : ℝ) * h3)
  have e3 : (1 : ℂ) + spinEta * omega ^ 2 + conj spinEta * (omega ^ 2) ^ 2 =
      (((3 - √3) / 2 : ℝ) : ℂ) := by
    rw [omega_sq_sq, omega_sq_eq]
    apply Complex.ext <;> simp [spinEta, omega] <;>
      (first
        | ring1
        | linear_combination (1 / 4 : ℝ) * h3)
  refine ⟨?_, ?_, ?_⟩
  · rw [circ_eigen _ _ _ 1 (by norm_num), e1]
  · rw [circ_eigen _ _ _ omega omega_cube, e2, zero_smul]
  · rw [circ_eigen _ _ _ (omega ^ 2) omega_sq_cube, e3]

/-- The three eigenvalues satisfy the Koide relation exactly. -/
theorem spin_gram_koide : koideQ ((3 + √3) / 2) 0 ((3 - √3) / 2) = 2 / 3 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold koideQ
  have hsum : (3 + √3) / 2 + 0 + (3 - √3) / 2 = 3 := by ring
  rw [hsum, div_eq_iff (by norm_num)]
  linear_combination (1 / 2 : ℝ) * h3

/-! ### Any three states: Koide ⇔ mean transition probability `1/2` -/

/-- For a Hermitian matrix with unit diagonal, `tr G²` counts the transition probabilities. -/
theorem gram_trace_sq (a b c : ℂ) :
    (!![1, a, conj c; conj a, 1, b; c, conj b, 1] * !![1, a, conj c; conj a, 1, b; c, conj b, 1]).trace
      = ((3 + 2 * (Complex.normSq a + Complex.normSq b + Complex.normSq c) : ℝ) : ℂ) := by
  have ha := Complex.mul_conj a
  have hb := Complex.mul_conj b
  have hc := Complex.mul_conj c
  simp only [Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  push_cast
  linear_combination 2 * ha + 2 * hb + 2 * hc

/-- The Koide relation for the eigenvalues of such a matrix says that the three transition
probabilities have mean `1/2`. -/
theorem gram_koide_iff (a b c : ℂ) :
    3 * (!![1, a, conj c; conj a, 1, b; c, conj b, 1] *
        !![1, a, conj c; conj a, 1, b; c, conj b, 1]).trace
      = 2 * (!![1, a, conj c; conj a, 1, b; c, conj b, 1] : Matrix (Fin 3) (Fin 3) ℂ).trace ^ 2 ↔
      Complex.normSq a + Complex.normSq b + Complex.normSq c = 3 / 2 := by
  rw [gram_trace_sq]
  have ht : (!![1, a, conj c; conj a, 1, b; c, conj b, 1] : Matrix (Fin 3) (Fin 3) ℂ).trace = 3 := by
    simp [Matrix.trace_fin_three]; norm_num
  rw [ht]
  constructor
  · intro h
    have h' : ((3 * (3 + 2 * (Complex.normSq a + Complex.normSq b + Complex.normSq c)) : ℝ) : ℂ)
        = ((18 : ℝ) : ℂ) := by push_cast at h ⊢; linear_combination h
    have := Complex.ofReal_injective h'
    linarith
  · intro h
    rw [h]; push_cast; norm_num

/-- Unit diagonal and all three transition probabilities `1/2`: the determinant of the circulant
depends only on the loop `b³`. -/
theorem unbiased_det (b : ℂ) (hb : Complex.normSq b = 1 / 2) :
    (circ 1 b (conj b)).det = ((2 * (b ^ 3).re - 1 / 2 : ℝ) : ℂ) := by
  have h1 : b * conj b = ((1 / 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, hb]
  have h2 : b ^ 3 + conj (b ^ 3) = ((2 * (b ^ 3).re : ℝ) : ℂ) := Complex.add_conj (b ^ 3)
  rw [map_pow] at h2
  rw [circ_det]
  push_cast at h1 h2 ⊢
  linear_combination h2 - 3 * h1

/-- The state with transition probability `1/2` and link phase `φ`: `e^{iφ}/√2`. -/
noncomputable def unbiasedB (φ : ℝ) : ℂ := ⟨√2 / 2 * Real.cos φ, √2 / 2 * Real.sin φ⟩

theorem unbiasedB_normSq (φ : ℝ) : Complex.normSq (unbiasedB φ) = 1 / 2 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsc := Real.sin_sq_add_cos_sq φ
  simp only [Complex.normSq_mk, unbiasedB]
  linear_combination (1 / 4 : ℝ) * (Real.cos φ ^ 2 + Real.sin φ ^ 2) * h2 + (1 / 2 : ℝ) * hsc

theorem spinEta_eq_unbiasedB : spinEta = unbiasedB (Real.pi / 12) := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [unbiasedB, cos_pi_div_twelve, sin_pi_div_twelve]
  apply Complex.ext <;> simp only [spinEta] <;>
    (first
      | linear_combination (-(1 + √3) / 8) * h2
      | linear_combination (-(√3 - 1) / 8) * h2)

/-- The determinant as a function of the flux `Φ = 3φ` through the triangle of states. -/
theorem unbiased_det_angle (φ : ℝ) :
    (circ 1 (unbiasedB φ) (conj (unbiasedB φ))).det =
      ((√2 / 2 * Real.cos (3 * φ) - 1 / 2 : ℝ) : ℂ) := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsc := Real.sin_sq_add_cos_sq φ
  rw [unbiased_det _ (unbiasedB_normSq φ)]
  congr 1
  have hre : (unbiasedB φ ^ 3).re =
      (√2 / 2 * Real.cos φ) ^ 3 - 3 * (√2 / 2 * Real.cos φ) * (√2 / 2 * Real.sin φ) ^ 2 := by
    simp [unbiasedB, pow_succ, Complex.mul_re, Complex.mul_im]; ring
  rw [hre, Real.cos_three_mul]
  linear_combination (√2 * Real.cos φ ^ 3 / 4 - 3 * √2 * Real.cos φ * Real.sin φ ^ 2 / 4) * h2
    - (3 / 2 : ℝ) * √2 * Real.cos φ * hsc

/-- The three states are linearly dependent exactly when `cos Φ = √2/2`, i.e. `Φ = ±π/4`. -/
theorem unbiased_singular_iff (φ : ℝ) :
    (circ 1 (unbiasedB φ) (conj (unbiasedB φ))).det = 0 ↔ Real.cos (3 * φ) = √2 / 2 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  rw [unbiased_det_angle]
  constructor
  · intro h
    have h' : √2 / 2 * Real.cos (3 * φ) - 1 / 2 = 0 := by exact_mod_cast h
    have : √2 * (Real.cos (3 * φ) - √2 / 2) = 0 := by linear_combination 2 * h' - (1 / 2 : ℝ) * h2
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hpos.ne'
    · linarith
  · intro h
    rw [h]
    have : √2 / 2 * (√2 / 2) - 1 / 2 = 0 := by linear_combination (1 / 4 : ℝ) * h2
    exact_mod_cast this

/-- For the lepton flux `Φ = 3·(2/9) = 2/3` the determinant is positive: the states are
independent (the electron is massive). -/
theorem lepton_flux_inside : 0 < √2 / 2 * Real.cos (3 * (2 / 9)) - 1 / 2 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hlt : Real.cos (Real.pi / 4) < Real.cos (3 * (2 / 9)) := by
    apply Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num)
    · linarith [Real.pi_pos]
    · linarith [Real.pi_gt_three]
  rw [Real.cos_pi_div_four] at hlt
  nlinarith

/-! ### The massless point and the angle of 15° -/

theorem tan_pi_div_twelve : Real.tan (Real.pi / 12) = 2 - √3 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h13 : (1 + √3 : ℝ) ≠ 0 := by positivity
  rw [Real.tan_eq_sin_div_cos, sin_pi_div_twelve, cos_pi_div_twelve]
  rw [div_eq_iff (by positivity)]
  linear_combination (√2 / 4) * h3

/-- At the massless point of the Koide circle the ratio of the two non-zero square roots is
`tan 15°`. -/
theorem massless_ratio_tan : (3 - √3) / 2 / ((3 + √3) / 2) = Real.tan (Real.pi / 12) := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [tan_pi_div_twelve, div_eq_iff (by positivity)]
  linear_combination (1 / 2 : ℝ) * h3

/-- The mass ratio at the massless point (Harari–Haut–Weyers 1978). -/
theorem massless_mass_ratio :
    ((3 - √3) / 2) ^ 2 / ((3 + √3) / 2) ^ 2 = (2 - √3) / (2 + √3) := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (√3 / 2) * h3

/-- The two non-zero weights are the probabilities "up" and "down" along the body diagonal for a
spin that points along a face axis (`cos β = 1/√3`). -/
theorem massless_weights :
    (3 + √3) / 2 / 3 = (1 + 1 / √3) / 2 ∧ (3 - √3) / 2 / 3 = (1 - 1 / √3) / 2 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : (√3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  constructor <;> field_simp <;>
    (first
      | linear_combination (1 : ℝ) * h3
      | linear_combination (-1 : ℝ) * h3)

/-! ### A cube root in the mixing matrix -/

/-- `exp(-iθσₓ)`. -/
noncomputable def xRot (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨Real.cos θ, 0⟩, ⟨0, -Real.sin θ⟩; ⟨0, -Real.sin θ⟩, ⟨Real.cos θ, 0⟩]

theorem xRot_mul (a b : ℝ) : xRot a * xRot b = xRot (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [xRot, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

/-- Three steps of `π/12` make the quarter-turn. -/
theorem xRot_cube :
    xRot (Real.pi / 12) * xRot (Real.pi / 12) * xRot (Real.pi / 12) = xRot (Real.pi / 4) := by
  rw [xRot_mul, xRot_mul]
  congr 1
  ring

/-- The quarter-turn carries the axis `z` to the axis `-y`. -/
theorem xRot_quarter_axes :
    xRot (Real.pi / 4) * spinProj (0, 0, 1) * (xRot (Real.pi / 4))ᴴ = spinProj (0, -1, 0) := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [xRot, spinProj, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Real.cos_pi_div_four, Real.sin_pi_div_four] <;>
    (first
      | linear_combination (1 / 4 : ℝ) * h2
      | linear_combination (-1 / 4 : ℝ) * h2)

end FHQM
