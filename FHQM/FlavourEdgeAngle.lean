/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.FlavourHexagon
import FHQM.KoideDesign

/-!
# The edge axis of the cube leaves the mixing angle free

R. Krishnan (*TM1 neutrino mixing with `sin θ₁₃ = (1/√3) sin(π/12)`*, arXiv:1912.02451) builds a
model on the symmetry group of the cube. In the basis of the cube the charged leptons are the
three states of the `120°` rotation, and the neutrino mass matrix is
`s·1 + f·Θ(α)` with a triplet `φ = (sin α/√2, -2cos α, -sin α/√2)` placed off the diagonal.
The pattern of the paper is obtained for `α = π/6`. This file records where that value comes
from, as far as algebra can tell.

**What the symmetry of the cube gives.**
* `edgeRot`: the two-fold rotation about the edge axis `(1, 0, 1)`; `edgeRot_sq`, `edgeRot_axis`;
* `edge_invariant_eigen`: every matrix that commutes with it has `(1, 0, 1)` as an eigenvector —
  this is the whole content of "TM1": the electron weight of that state is `2/3`
  (`edge_axis_weight`);
* `edgeTheta_invariant`: `Θ(α)` is invariant for **every** `α`;
* `edgeTheta_axis`, `edgeTheta_minus`, `edgeTheta_plus`: its eigenvectors and eigenvalues
  `-2cos α`, `cos α - 1`, `cos α + 1`; the two other eigenvectors are turned by `α/2` away from
  the tribimaximal ones (`edgeMinus_unit`, `edgePlus_unit`, `edgeMinus_sum`, `edgePlus_sum`), so
  the electron weights are `2/3`, `cos²(α/2)/3`, `sin²(α/2)/3`;
* `edge_angle_free`: every value of `|U_e3|²` between `0` and `1/3` occurs for some `α`.

So the symmetry of the cube fixes the first column of the mixing matrix and says nothing about the
angle (the author states this too: the group `S₄` alone does not fix the alignment).

**How the paper fixes the angle.**
* `krishnan_potential_circle`: the potential of the paper gives `sin α = √(8-κ)/3`,
  `cos α = √(1+κ)/3` with a free ratio `κ` of couplings — a point of the unit circle for every
  `κ` between `-1` and `8`;
* `krishnan_potential_tuning`: `α = π/6` needs `κ = 23/4`. (The paper then replaces the tuning by
  an auxiliary group of order `995328` whose representation contains the phases `e^{iπ/12}`.)

**The predictions for `α/2 = π/12`.**
* `tm1_pi_div_twelve` (in `FlavourHexagon`): `sin²θ₁₃ = (2 - √3)/12`;
* `krishnan_theta12`: `sin²θ₁₂ = (2 + √3)/(10 + √3)`;
* `krishnan_eigenvalues`: the eigenvalues of `Θ` are `-√3`, `√3/2 - 1`, `√3/2 + 1`;
  `krishnan_eigen_ratio`: the ratio of the last two is `-(2 - √3)/(2 + √3)`, the mass ratio of the
  massless point of the Koide circle (`massless_mass_ratio` in `KoideSpin`), with a minus sign;
* `krishnan_sum_rule`: with inverse masses `(λᵢ + r)/m` the three masses obey
  `-2/m₁ + (1 + 3√3/2)/m₂ + (1 - 3√3/2)/m₃ = 0`.

Numbers, the comparison with data and a correction to the neutrino masses quoted in the paper are
in `scripts/krishnan_tm1.py` and `docs/KRISHNAN_PI12.md`.
-/

namespace FHQM
open Matrix

/-! ### The symmetry -/

/-- The two-fold rotation about the edge axis `(1, 0, 1)`. -/
def edgeRot : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 0, -1, 0; 1, 0, 0]

theorem edgeRot_sq : edgeRot * edgeRot = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [edgeRot, Matrix.mul_apply, Fin.sum_univ_three]

theorem edgeRot_axis : edgeRot *ᵥ ![1, 0, 1] = ![1, 0, 1] := by
  ext i
  fin_cases i <;> simp [edgeRot, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Any matrix that commutes with the edge rotation has the edge axis as an eigenvector. -/
theorem edge_invariant_eigen (M : Matrix (Fin 3) (Fin 3) ℝ) (h : edgeRot * M = M * edgeRot) :
    M *ᵥ ![1, 0, 1] = (M 0 0 + M 0 2) • ![1, 0, 1] := by
  have h10 := congrFun (congrFun h 1) 0
  have h20 := congrFun (congrFun h 2) 0
  have h22 := congrFun (congrFun h 2) 2
  simp [edgeRot, Matrix.mul_apply, Fin.sum_univ_three] at h10 h20 h22
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · linarith
  · linarith

/-- The weight of the edge axis `(1, 0, 1)` on the electron state `(1, 1, 1)/√3`. -/
theorem edge_axis_weight : ((1 : ℝ) + 0 + 1) ^ 2 / (3 * (1 ^ 2 + 0 ^ 2 + 1 ^ 2)) = 2 / 3 := by
  norm_num

/-! ### The matrix of the model -/

/-- The triplet `(sin α/√2, -2cos α, -sin α/√2)` placed off the diagonal
(`1/√2` is written as `√2/2`). -/
noncomputable def edgeTheta (α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -(√2 / 2 * Real.sin α), -(2 * Real.cos α);
     -(√2 / 2 * Real.sin α), 0, √2 / 2 * Real.sin α;
     -(2 * Real.cos α), √2 / 2 * Real.sin α, 0]

/-- The matrix is invariant under the edge rotation for every value of the angle. -/
theorem edgeTheta_invariant (α : ℝ) : edgeRot * edgeTheta α * edgeRot = edgeTheta α := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [edgeRot, edgeTheta, Matrix.mul_apply, Fin.sum_univ_three]

theorem edgeTheta_axis (α : ℝ) :
    edgeTheta α *ᵥ ![1, 0, 1] = (-(2 * Real.cos α)) • ![1, 0, 1] := by
  ext i
  fin_cases i <;> simp [edgeTheta, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The eigenvector turned by `h = α/2` from the axis `(0, 1, 0)`. -/
theorem edgeTheta_minus (h : ℝ) :
    edgeTheta (2 * h) *ᵥ ![√2 / 2 * Real.sin h, Real.cos h, -(√2 / 2 * Real.sin h)] =
      (Real.cos (2 * h) - 1) • ![√2 / 2 * Real.sin h, Real.cos h, -(√2 / 2 * Real.sin h)] := by
  have hw : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsc := Real.sin_sq_add_cos_sq h
  ext i
  fin_cases i
  · simp only [edgeTheta, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Real.sin_two_mul,
      Real.cos_two_mul, Fin.zero_eta, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [edgeTheta, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Real.sin_two_mul,
      Real.cos_two_mul, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply, smul_eq_mul]
    linear_combination (-(Real.sin h ^ 2 * Real.cos h)) * hw - 2 * Real.cos h * hsc
  · simp only [edgeTheta, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Real.sin_two_mul,
      Real.cos_two_mul, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply, smul_eq_mul]
    ring

/-- The eigenvector turned by `h = α/2` from the axis `(-1, 0, 1)/√2`. -/
theorem edgeTheta_plus (h : ℝ) :
    edgeTheta (2 * h) *ᵥ ![-(√2 / 2 * Real.cos h), Real.sin h, √2 / 2 * Real.cos h] =
      (Real.cos (2 * h) + 1) • ![-(√2 / 2 * Real.cos h), Real.sin h, √2 / 2 * Real.cos h] := by
  have hw : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsc := Real.sin_sq_add_cos_sq h
  ext i
  fin_cases i
  · simp only [edgeTheta, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Real.sin_two_mul,
      Real.cos_two_mul, Fin.zero_eta, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply, smul_eq_mul]
    linear_combination (-(√2 * Real.cos h)) * hsc
  · simp only [edgeTheta, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Real.sin_two_mul,
      Real.cos_two_mul, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply, smul_eq_mul]
    linear_combination (Real.sin h * Real.cos h ^ 2) * hw
  · simp only [edgeTheta, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Real.sin_two_mul,
      Real.cos_two_mul, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply, smul_eq_mul]
    linear_combination (√2 * Real.cos h) * hsc

theorem edgeMinus_unit (h : ℝ) :
    (√2 / 2 * Real.sin h) ^ 2 + Real.cos h ^ 2 + (-(√2 / 2 * Real.sin h)) ^ 2 = 1 := by
  have hw : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsc := Real.sin_sq_add_cos_sq h
  linear_combination (Real.sin h ^ 2 / 2) * hw + hsc

theorem edgePlus_unit (h : ℝ) :
    (-(√2 / 2 * Real.cos h)) ^ 2 + Real.sin h ^ 2 + (√2 / 2 * Real.cos h) ^ 2 = 1 := by
  have hw : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsc := Real.sin_sq_add_cos_sq h
  linear_combination (Real.cos h ^ 2 / 2) * hw + hsc

/-- The weight of the second eigenvector on the electron state is `cos²(α/2)/3`. -/
theorem edgeMinus_sum (h : ℝ) :
    (√2 / 2 * Real.sin h + Real.cos h + -(√2 / 2 * Real.sin h)) ^ 2 / 3 = Real.cos h ^ 2 / 3 := by
  ring

/-- The weight of the third eigenvector on the electron state is `sin²(α/2)/3` — this is
`|U_e3|²`. -/
theorem edgePlus_sum (h : ℝ) :
    (-(√2 / 2 * Real.cos h) + Real.sin h + √2 / 2 * Real.cos h) ^ 2 / 3 = Real.sin h ^ 2 / 3 := by
  ring

/-- The symmetry leaves the angle free: every value of `|U_e3|²` in `[0, 1/3]` occurs. -/
theorem edge_angle_free (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1 / 3) :
    ∃ h : ℝ, Real.sin h ^ 2 / 3 = p := by
  refine ⟨Real.arcsin (√(3 * p)), ?_⟩
  have hle : √(3 * p) ≤ 1 := Real.sqrt_le_one.mpr (by linarith) |>.trans le_rfl
  have hge : (-1 : ℝ) ≤ √(3 * p) := by linarith [Real.sqrt_nonneg (3 * p)]
  rw [Real.sin_arcsin hge hle, Real.sq_sqrt (by linarith)]
  ring

/-! ### How the paper fixes the angle -/

/-- The potential of the paper puts `(cos α, sin α)` on the unit circle for every admissible
ratio `κ` of couplings. -/
theorem krishnan_potential_circle (κ : ℝ) (h0 : -1 ≤ κ) (h1 : κ ≤ 8) :
    (√(8 - κ) / 3) ^ 2 + (√(1 + κ) / 3) ^ 2 = 1 := by
  rw [div_pow, div_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
  ring

/-- The value `α = π/6` needs `κ = 23/4`. -/
theorem krishnan_potential_tuning :
    √(8 - 23 / 4) / 3 = Real.sin (Real.pi / 6) ∧ √(1 + 23 / 4) / 3 = Real.cos (Real.pi / 6) := by
  have e1 : (8 - 23 / 4 : ℝ) = (3 / 2) ^ 2 := by norm_num
  have e2 : (1 + 23 / 4 : ℝ) = (3 / 2) ^ 2 * 3 := by norm_num
  rw [Real.sin_pi_div_six, Real.cos_pi_div_six, e1, e2, Real.sqrt_sq (by norm_num),
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  constructor <;> ring

/-! ### The predictions for `α/2 = π/12` -/

theorem cos_sq_pi_div_twelve : Real.cos (Real.pi / 12) ^ 2 = (2 + √3) / 4 := by
  rw [Real.cos_sq, show 2 * (Real.pi / 12) = Real.pi / 6 by ring, Real.cos_pi_div_six]
  ring

theorem sin_sq_pi_div_twelve : Real.sin (Real.pi / 12) ^ 2 = (2 - √3) / 4 := by
  have h := Real.sin_sq_add_cos_sq (Real.pi / 12)
  rw [cos_sq_pi_div_twelve] at h
  linarith

/-- `sin²θ₁₂ = |U_e2|² / (1 - |U_e3|²)` for the rotation angle `π/12`. -/
theorem krishnan_theta12 :
    Real.cos (Real.pi / 12) ^ 2 / 3 / (1 - Real.sin (Real.pi / 12) ^ 2 / 3) =
      (2 + √3) / (10 + √3) := by
  have h3 : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  rw [cos_sq_pi_div_twelve, sin_sq_pi_div_twelve, div_eq_div_iff (by nlinarith) (by positivity)]
  ring

/-- The eigenvalues of `Θ(π/6)`. -/
theorem krishnan_eigenvalues :
    -(2 * Real.cos (Real.pi / 6)) = -√3 ∧ Real.cos (Real.pi / 6) - 1 = √3 / 2 - 1 ∧
      Real.cos (Real.pi / 6) + 1 = √3 / 2 + 1 := by
  rw [Real.cos_pi_div_six]
  refine ⟨by ring, rfl, rfl⟩

/-- The ratio of the two eigenvalues of the rotated block. -/
theorem krishnan_eigen_ratio : (√3 / 2 - 1) / (√3 / 2 + 1) = -((2 - √3) / (2 + √3)) := by
  have h3 : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  rw [neg_div', div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The sum rule for the inverse masses `1/mᵢ = (λᵢ + r)/m` of the model. -/
theorem krishnan_sum_rule (r m : ℝ) :
    -2 * ((-√3 + r) / m) + (1 + 3 * √3 / 2) * ((√3 / 2 - 1 + r) / m)
      + (1 - 3 * √3 / 2) * ((√3 / 2 + 1 + r) / m) = 0 := by
  ring

end FHQM
