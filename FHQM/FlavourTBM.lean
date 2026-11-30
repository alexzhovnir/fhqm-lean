/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.KoideTriality

/-!
# Full columns of the mixing matrix from the star tetrahedron

`FlavourColumn` gives one entry of the fixed column — the one in the row of the generation that
sits on the axis `(1,1,1)`. With the charges `1, ω, ω²` of `KoideTriality` the other two rows can
be computed as well.

If the charged leptons are the three states `(1, w, w²)/√3` of the three-fold rotation and a
neutrino state is a real direction `n` (the axis of a two-fold rotation), the squared modulus of
the mixing-matrix entry is `chargeWeight w n = |n₁ + w n₂ + w² n₃|² / (3 |n|²)`.

* `chargeWeight_one`: on the axis generation it is `cos²` of the angle between `n` and `(1,1,1)`;
* `chargeWeight_omega`, `chargeWeight_omega_sq`, `chargeWeight_mu_tau`: for a real direction the
  other two generations always get equal weights, `(1 - cos²)/2` each — the two entries below
  the first one in a fixed column are equal;
* `chargeWeight_total`: the three weights sum to `1`.

For the three mutually perpendicular two-fold axes of the cube (`klein_axes_orthogonal`,
`cubeS_cubeU_comm`):

* `tbm_column_one`: axis `(0,1,1)` of `cubeU` gives `(2/3, 1/6, 1/6)` (pattern TM1);
* `tbm_column_two`: axis `(1,0,0)` of `cubeS` gives `(1/3, 1/3, 1/3)` (pattern TM2);
* `tbm_column_three`: axis `(0,1,-1)` of `cubeR = cubeS ∘ cubeU` gives `(0, 1/2, 1/2)`.

Together these are the three columns of the tribimaximal pattern of Harrison, Perkins and Scott.
That the cube group produces it this way is known (Lam, arXiv:0804.2622); here it is checked in
Lean. The third column would mean `θ₁₃ = 0`, which is excluded by experiment, so in nature the
rotation `cubeR` — the one that reverses the flux in `KoideTriality` — is broken in both sectors.
-/

namespace FHQM

open Complex

/-- Squared modulus of the component of the real direction `n` on the generation of charge `w`
(a cube root of unity): `|n₁ + w n₂ + w² n₃|² / (3 |n|²)`. For real `n` the charges `w` and
`w⁻¹` give the same value. -/
noncomputable def chargeWeight (w : ℂ) (n : ℝ × ℝ × ℝ) : ℝ :=
  Complex.normSq (n.1 + w * n.2.1 + w ^ 2 * n.2.2) / (3 * (n.1 ^ 2 + n.2.1 ^ 2 + n.2.2 ^ 2))

theorem normSq_charge_one (x y z : ℝ) :
    Complex.normSq ((x : ℂ) + 1 * y + 1 ^ 2 * z) = (x + y + z) ^ 2 := by
  have : ((x : ℂ) + 1 * y + 1 ^ 2 * z) = ((x + y + z : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.normSq_ofReal]; ring

theorem normSq_charge_omega (x y z : ℝ) :
    Complex.normSq ((x : ℂ) + omega * y + omega ^ 2 * z) =
      (3 * (x ^ 2 + y ^ 2 + z ^ 2) - (x + y + z) ^ 2) / 2 := by
  have h3 : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [omega_sq_eq]
  simp [Complex.normSq_apply, omega]
  linear_combination ((y - z) ^ 2 / 4) * h3

theorem normSq_charge_omega_sq (x y z : ℝ) :
    Complex.normSq ((x : ℂ) + omega ^ 2 * y + (omega ^ 2) ^ 2 * z) =
      (3 * (x ^ 2 + y ^ 2 + z ^ 2) - (x + y + z) ^ 2) / 2 := by
  have h3 : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [omega_sq_sq, omega_sq_eq]
  simp [Complex.normSq_apply, omega]
  linear_combination ((y - z) ^ 2 / 4) * h3

/-- On the axis generation the weight is `cos²` of the angle with `(1,1,1)`. -/
theorem chargeWeight_one (n : ℝ × ℝ × ℝ) :
    chargeWeight 1 n = (n.1 + n.2.1 + n.2.2) ^ 2 / (3 * (n.1 ^ 2 + n.2.1 ^ 2 + n.2.2 ^ 2)) := by
  rw [chargeWeight, normSq_charge_one]

/-- For a real direction, the generation of charge `ω` gets half of what the axis generation
leaves. -/
theorem chargeWeight_omega (n : ℝ × ℝ × ℝ) (hn : n.1 ^ 2 + n.2.1 ^ 2 + n.2.2 ^ 2 ≠ 0) :
    chargeWeight omega n = (1 - chargeWeight 1 n) / 2 := by
  rw [chargeWeight, chargeWeight, normSq_charge_one, normSq_charge_omega]
  field_simp

theorem chargeWeight_omega_sq (n : ℝ × ℝ × ℝ) (hn : n.1 ^ 2 + n.2.1 ^ 2 + n.2.2 ^ 2 ≠ 0) :
    chargeWeight (omega ^ 2) n = (1 - chargeWeight 1 n) / 2 := by
  rw [chargeWeight, chargeWeight, normSq_charge_one, normSq_charge_omega_sq]
  field_simp

/-- The two generations with non-trivial charge always get equal weights. -/
theorem chargeWeight_mu_tau (n : ℝ × ℝ × ℝ) (hn : n.1 ^ 2 + n.2.1 ^ 2 + n.2.2 ^ 2 ≠ 0) :
    chargeWeight omega n = chargeWeight (omega ^ 2) n := by
  rw [chargeWeight_omega n hn, chargeWeight_omega_sq n hn]

theorem chargeWeight_total (n : ℝ × ℝ × ℝ) (hn : n.1 ^ 2 + n.2.1 ^ 2 + n.2.2 ^ 2 ≠ 0) :
    chargeWeight 1 n + chargeWeight omega n + chargeWeight (omega ^ 2) n = 1 := by
  rw [chargeWeight_omega n hn, chargeWeight_omega_sq n hn]; ring

/-! ### The three perpendicular two-fold axes of the cube -/

theorem cubeS_cubeU_comm (v : ℝ × ℝ × ℝ) : cubeS (cubeU v) = cubeU (cubeS v) := rfl

/-- The axes `(1,0,0)`, `(0,1,1)`, `(0,1,-1)` of `cubeS`, `cubeU`, `cubeR` are mutually
perpendicular. -/
theorem klein_axes_orthogonal :
    (1 : ℝ) * 0 + 0 * 1 + 0 * 1 = 0 ∧ (1 : ℝ) * 0 + 0 * 1 + 0 * (-1) = 0 ∧
      (0 : ℝ) * 0 + 1 * 1 + 1 * (-1) = 0 := by
  norm_num

/-- First column of the tribimaximal pattern: the edge axis `(0,1,1)` of `cubeU` (TM1). -/
theorem tbm_column_one :
    chargeWeight 1 (0, 1, 1) = 2 / 3 ∧ chargeWeight omega (0, 1, 1) = 1 / 6 ∧
      chargeWeight (omega ^ 2) (0, 1, 1) = 1 / 6 := by
  have h1 : chargeWeight 1 (0, 1, 1) = 2 / 3 := by rw [chargeWeight_one]; norm_num
  refine ⟨h1, ?_, ?_⟩
  · rw [chargeWeight_omega _ (by norm_num), h1]; norm_num
  · rw [chargeWeight_omega_sq _ (by norm_num), h1]; norm_num

/-- Second column: the face axis `(1,0,0)` of `cubeS` (TM2). -/
theorem tbm_column_two :
    chargeWeight 1 (1, 0, 0) = 1 / 3 ∧ chargeWeight omega (1, 0, 0) = 1 / 3 ∧
      chargeWeight (omega ^ 2) (1, 0, 0) = 1 / 3 := by
  have h1 : chargeWeight 1 (1, 0, 0) = 1 / 3 := by rw [chargeWeight_one]; norm_num
  refine ⟨h1, ?_, ?_⟩
  · rw [chargeWeight_omega _ (by norm_num), h1]; norm_num
  · rw [chargeWeight_omega_sq _ (by norm_num), h1]; norm_num

/-- Third column: the edge axis `(0,1,-1)` of `cubeR = cubeS ∘ cubeU`: `θ₁₃ = 0` and maximal
`θ₂₃`. -/
theorem tbm_column_three :
    chargeWeight 1 (0, 1, -1) = 0 ∧ chargeWeight omega (0, 1, -1) = 1 / 2 ∧
      chargeWeight (omega ^ 2) (0, 1, -1) = 1 / 2 := by
  have h1 : chargeWeight 1 (0, 1, -1) = 0 := by rw [chargeWeight_one]; norm_num
  refine ⟨h1, ?_, ?_⟩
  · rw [chargeWeight_omega _ (by norm_num), h1]; norm_num
  · rw [chargeWeight_omega_sq _ (by norm_num), h1]; norm_num

end FHQM
