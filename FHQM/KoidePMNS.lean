/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.KoideRadian

/-!
# Neutrino mixing from the structure of the masses: what is exact

A test fixed in advance (`the pre-registration log`, section 7): does the structure of the lepton masses
give the neutrino mixing matrix without free parameters? The numerical answer is no (section BB of
`scripts/koide_bridges.py`): none of the 108 variants passes. The exact parts are here.

* `circulant_fourier_row₁`, `circulant_fourier_row₂`, `circulant_fourier_row₃`: the vector
  `(1, ω, ω²)` with `ω³ = 1` is an eigenvector of the circulant matrix with first row `(1, b, c)`
  for **all** `b, c`. So the eigenvectors of the root-mass matrix of the charged leptons do not
  depend on Brannen's angle: `2/9` cannot show up in the mixing through them.
* `silver_vector`: `(1, 1 + √2)` is an eigenvector of the block `[[0, 1], [1, 2]]` of the silver
  neutrino matrix with the eigenvalue `1 + √2`; `silver_angle`: its direction is `tan(3π/8)`,
  i.e. the mixing angle of the block is `π/8`.
-/

namespace FHQM

open Real

theorem circulant_fourier_row₁ (ω b c : ℂ) :
    1 * 1 + b * ω + c * ω ^ 2 = (1 + b * ω + c * ω ^ 2) * 1 := by ring

theorem circulant_fourier_row₂ (ω b c : ℂ) (h : ω ^ 3 = 1) :
    c * 1 + 1 * ω + b * ω ^ 2 = (1 + b * ω + c * ω ^ 2) * ω := by
  linear_combination (-c) * h

theorem circulant_fourier_row₃ (ω b c : ℂ) (h : ω ^ 3 = 1) :
    b * 1 + c * ω + 1 * ω ^ 2 = (1 + b * ω + c * ω ^ 2) * ω ^ 2 := by
  linear_combination (-(b + c * ω)) * h

/-- `(1, 1 + √2)` is an eigenvector of `[[0, 1], [1, 2]]` with the eigenvalue `1 + √2`. -/
theorem silver_vector :
    (0 : ℝ) * 1 + 1 * (1 + √2) = (1 + √2) * 1 ∧ (1 : ℝ) * 1 + 2 * (1 + √2) = (1 + √2) * (1 + √2) := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · ring
  · linear_combination (-1 : ℝ) * h2

/-- Its direction: `tan(3π/8) = 1 + √2`; the mixing angle of the block is `π/2 − 3π/8 = π/8`. -/
theorem silver_angle : Real.tan (3 * π / 8) = 1 + √2 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : Real.cos (3 * π / 8) ≠ 0 := by
    apply ne_of_gt
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [Real.pi_pos]
  have hs : Real.sin (3 * π / 4) = √2 / 2 := by
    rw [show 3 * π / 4 = π - π / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hco : Real.cos (3 * π / 4) = -(√2 / 2) := by
    rw [show 3 * π / 4 = π - π / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  have h2s : Real.sin (3 * π / 4) = 2 * Real.sin (3 * π / 8) * Real.cos (3 * π / 8) := by
    rw [← Real.sin_two_mul]; congr 1; ring
  have h2c : Real.cos (3 * π / 4) = 2 * Real.cos (3 * π / 8) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; congr 1; ring
  rw [Real.tan_eq_sin_div_cos, div_eq_iff hc]
  have hcc : Real.cos (3 * π / 8) ^ 2 = (2 - √2) / 4 := by linarith
  have key : (Real.sin (3 * π / 8) - (1 + √2) * Real.cos (3 * π / 8)) * (2 * Real.cos (3 * π / 8)) = 0 := by
    have : 2 * Real.sin (3 * π / 8) * Real.cos (3 * π / 8) = √2 / 2 := by linarith
    nlinarith [h2, hcc, this]
  rcases mul_eq_zero.mp key with h | h
  · linarith
  · exact absurd (by linarith : Real.cos (3 * π / 8) = 0) hc

end FHQM
