/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.FlavourGeometry

/-!
# Mixing angles from the axes of the cube and the icosahedron

In models with residual symmetries `G_e = Z_k` (charged leptons) and `G_ν = Z_2` (neutrinos) inside
a rotation group of a regular solid, one column of the mixing matrix is fixed: the electron
component of the fixed column is the cosine of the angle between the `k`-fold axis of `G_e` and the
two-fold axis of `G_ν`.  (This identification is the standard one in the literature; here we
prove the geometry and the resulting sum rules, and check the numbers against Table 2 of
Petcov–Titov, arXiv:2511.19408.)

Rotations are written as explicit maps on triples.

* cube: three-fold axis `(1,1,1)` (`cubeT`), two-fold axes `(1,0,0)` (`cubeS`) and `(0,1,1)`
  (`cubeU`); squared cosines `1/3` and `2/3` (`cube_cos_sq_face`, `cube_cos_sq_edge`);
* icosahedron with vertices `(0, ±1, ±φ)` and cyclic permutations: five-fold rotation `icoR`
  about the vertex `(0,1,φ)` — it fixes the axis, preserves lengths, maps the vertex `(1,φ,0)` to
  the vertex `(-1,φ,0)` and has trace `φ = 1 + 2 cos (2π/5)`; two-fold axes `(0,1,0)`, `(0,0,1)`;
  squared cosines `1/(2+φ)` and `(1+φ)/(2+φ)` (`ico_cos_sq_y`, `ico_cos_sq_z`);
* sum rules (`sumrule_B1`, `sumrule_B2`): with `|U_e2|² = sin²θ₁₂ cos²θ₁₃ = a` one gets
  `sin²θ₁₂ = a / (1 - sin²θ₁₃)`; with `|U_e1|² = cos²θ₁₂ cos²θ₁₃ = b` one gets
  `sin²θ₁₂ = 1 - b / (1 - sin²θ₁₃)`;
* values at `sin²θ₁₃ = 0.022` (`tm2_value`, `tm1_value`, `golden_value`): TM2 (cube, `1/3`) gives
  `0.3408…`, TM1 (cube, `2/3`) gives `0.3183…`, the icosahedral case `1/(2+φ)` lies in
  `(0.282, 0.283)`.
-/

namespace FHQM
open Real

/-! ### Cube -/

/-- Three-fold rotation about `(1,1,1)`. -/
def cubeT (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (v.2.1, v.2.2, v.1)
/-- Two-fold rotation about `(1,0,0)`. -/
def cubeS (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (v.1, -v.2.1, -v.2.2)
/-- Two-fold rotation about `(0,1,1)`. -/
def cubeU (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (-v.1, v.2.2, v.2.1)

theorem cubeT_order (v : ℝ × ℝ × ℝ) : cubeT (cubeT (cubeT v)) = v := rfl
theorem cubeT_axis : cubeT (1, 1, 1) = (1, 1, 1) := rfl
theorem cubeS_order (v : ℝ × ℝ × ℝ) : cubeS (cubeS v) = v := by simp [cubeS]
theorem cubeS_axis : cubeS (1, 0, 0) = (1, 0, 0) := by simp [cubeS]
theorem cubeU_order (v : ℝ × ℝ × ℝ) : cubeU (cubeU v) = v := by simp [cubeU]
theorem cubeU_axis : cubeU (0, 1, 1) = (0, 1, 1) := by simp [cubeU]

/-- Squared cosine between `(1,1,1)` and the face axis `(1,0,0)`: the trimaximal column (TM2). -/
theorem cube_cos_sq_face :
    ((1 : ℝ) * 1 + 1 * 0 + 1 * 0) ^ 2 / ((1 ^ 2 + 1 ^ 2 + 1 ^ 2) * (1 ^ 2 + 0 ^ 2 + 0 ^ 2)) = 1 / 3 := by
  norm_num

/-- Squared cosine between `(1,1,1)` and the edge axis `(0,1,1)`: the first TBM column (TM1). -/
theorem cube_cos_sq_edge :
    ((1 : ℝ) * 0 + 1 * 1 + 1 * 1) ^ 2 / ((1 ^ 2 + 1 ^ 2 + 1 ^ 2) * (0 ^ 2 + 1 ^ 2 + 1 ^ 2)) = 2 / 3 := by
  norm_num

/-! ### Icosahedron -/

/-- Five-fold rotation about the vertex `(0, 1, φ)`. -/
noncomputable def icoR (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (((phi - 1) * v.1 - phi * v.2.1 + v.2.2) / 2,
   (phi * v.1 + v.2.1 + (phi - 1) * v.2.2) / 2,
   (-v.1 + (phi - 1) * v.2.1 + phi * v.2.2) / 2)

theorem icoR_axis : icoR (0, 1, phi) = (0, 1, phi) := by
  simp only [icoR, Prod.mk.injEq]
  refine ⟨by ring, by linear_combination (1 / 2 : ℝ) * phi_sq, by linear_combination (1 / 2 : ℝ) * phi_sq⟩

theorem icoR_isometry (x y z : ℝ) :
    (icoR (x, y, z)).1 ^ 2 + (icoR (x, y, z)).2.1 ^ 2 + (icoR (x, y, z)).2.2 ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  simp only [icoR]
  linear_combination ((x ^ 2 + y ^ 2 + z ^ 2 - x * y + x * z + y * z) / 2) * phi_sq

/-- `icoR` maps the vertex `(1, φ, 0)` to the vertex `(-1, φ, 0)`. -/
theorem icoR_vertex : icoR (1, phi, 0) = (-1, phi, 0) := by
  simp only [icoR, Prod.mk.injEq]
  refine ⟨by linear_combination (-1 / 2 : ℝ) * phi_sq, by ring, by linear_combination (1 / 2 : ℝ) * phi_sq⟩

/-- The trace of `icoR` is `φ = 1 + 2 cos (2π/5)`: a rotation by `72°`. -/
theorem icoR_trace : (phi - 1) / 2 + 1 / 2 + phi / 2 = 1 + 2 * cos (2 * (π / 5)) := by
  rw [cos_two_mul, grb_cos]
  linear_combination (-1 : ℝ) * phi_sq

/-- Squared cosine between the five-fold axis `(0,1,φ)` and the two-fold axis `(0,1,0)`. -/
theorem ico_cos_sq_y :
    ((0 : ℝ) * 0 + 1 * 1 + phi * 0) ^ 2 / ((0 ^ 2 + 1 ^ 2 + phi ^ 2) * (0 ^ 2 + 1 ^ 2 + 0 ^ 2)) =
      1 / (2 + phi) := by
  have h1 : (0 : ℝ) ^ 2 + 1 ^ 2 + phi ^ 2 = 2 + phi := by linear_combination phi_sq
  rw [h1]; norm_num

/-- Squared cosine between the five-fold axis `(0,1,φ)` and the two-fold axis `(0,0,1)`. -/
theorem ico_cos_sq_z :
    ((0 : ℝ) * 0 + 1 * 0 + phi * 1) ^ 2 / ((0 ^ 2 + 1 ^ 2 + phi ^ 2) * (0 ^ 2 + 0 ^ 2 + 1 ^ 2)) =
      (1 + phi) / (2 + phi) := by
  have h1 : (0 : ℝ) ^ 2 + 1 ^ 2 + phi ^ 2 = 2 + phi := by linear_combination phi_sq
  have h2 : ((0 : ℝ) * 0 + 1 * 0 + phi * 1) ^ 2 = 1 + phi := by linear_combination phi_sq
  rw [h1, h2]; norm_num

/-! ### Sum rules -/

/-- Fixed second column: `sin²θ₁₂ cos²θ₁₃ = a`. -/
theorem sumrule_B1 {s12 s13 a : ℝ} (h13 : s13 ≠ 1) (h : s12 * (1 - s13) = a) :
    s12 = a / (1 - s13) := by
  rw [eq_div_iff (sub_ne_zero.2 (Ne.symm h13)), h]

/-- Fixed first column: `cos²θ₁₂ cos²θ₁₃ = b`. -/
theorem sumrule_B2 {s12 s13 b : ℝ} (h13 : s13 ≠ 1) (h : (1 - s12) * (1 - s13) = b) :
    s12 = 1 - b / (1 - s13) := by
  have h' : (1 : ℝ) - s13 ≠ 0 := sub_ne_zero.2 (Ne.symm h13)
  rw [← h, mul_div_assoc, div_self h']; ring

theorem tm2_value : (1 / 3 : ℝ) / (1 - 0.022) = 500 / 1467 := by norm_num
theorem tm1_value : (1 : ℝ) - (2 / 3) / (1 - 0.022) = 467 / 1467 := by norm_num

/-- The icosahedral (golden-ratio) value at `sin²θ₁₃ = 0.022`. -/
theorem golden_value : 0.282 < 1 / (2 + phi) / (1 - 0.022) ∧ 1 / (2 + phi) / (1 - 0.022) < 0.283 := by
  have h5a : (2.236 : ℝ) < √5 := by
    rw [show (2.236 : ℝ) = √(2.236 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h5b : √5 < (2.2361 : ℝ) := by
    rw [show (2.2361 : ℝ) = √(2.2361 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hp : phi = (1 + √5) / 2 := rfl
  have hpos : (0 : ℝ) < 2 + phi := by have := phi_pos; positivity
  rw [div_div, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity), hp]
  constructor <;> nlinarith

end FHQM
