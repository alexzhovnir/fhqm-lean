/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.KoideConic

/-!
# One conic for both lepton sectors: Koide's `2/3` and Alikhanov's `√2`

I. Alikhanov (arXiv:2601.18781, 2610.06738; read: the abstracts and sections 2–3 of the first)
proposed for the neutrino mass splittings
`(√Δm²₃₁ + √Δm²₂₁)/(√Δm²₃₁ − √Δm²₂₁) = √2`, equivalently
`(Δm²₂₁ + Δm²₃₁)/(√Δm²₂₁ + √Δm²₃₁)² = 3/4` and `(Δm²₂₁/Δm²₃₁)^{1/4} = tan(π/8)`; with the
207-day JUNO data the left-hand side is `1.4143 ± 0.0037`. A. Strumia (arXiv:2610.10696, read in
full) realises it by the 'silver' texture with masses `m₀ (0, √2 − 1, √2 + 1)` and writes both
relations as `Q_N = (N + 1)/(2N)`. Those statements are theirs.

What is added here is the common geometric form. With `u(ν) = 1 + e cos ν` (the reciprocal focal
distance on a conic of eccentricity `e`, `FHQM.KoideConic`):
* charged leptons: `√m_k ∝ u` at three points `120°` apart, `Q₃ = (1 + e²/2)/3` (`conic_ratio`);
* neutrinos (if the lightest is massless): the two extreme values `e + 1` and `e − 1`, so
  `(m₃ + m₂)/(m₃ − m₂) = e` (`alikhanov_conic`) and `Q₂ = (1 + 1/e²)/2` (`alikhanov_ratio`).
Koide's `2/3` and Alikhanov's `3/4` are the same statement `e² = 2` (`koide_alikhanov_same`).

* `brannen_range`: `1 − √2 ≤ 1 + √2 cos θ ≤ 1 + √2`: the extreme values of the function whose
  three samples are the charged roots;
* `silver_eigen`, `silver_operator_mean`: they are the eigenvalues of the matrix `[[2,1],[1,0]]`,
  whose mean value in the state `(cos(θ/2), sin(θ/2))` is `1 + cos θ + sin θ`
  (`dirac_plane_brannen`: Brannen's `1 + √2 cos(θ − π/4)`);
* `silver_mass_ratio`, `silver_fourth`, `sagitta_ratio`: `m₂/m₃ = (√2 − 1)/(√2 + 1) = 3 − 2√2`,
  its square `17 − 12√2`, and the same ratio as the two parts into which a side of the inscribed
  square cuts the diameter;
* `midpoint_rule`: `(1/N + 1)/2 = (N + 1)/(2N)`.

The angle `2/9` does not enter the neutrino relation.
-/

namespace FHQM

open Real

/-- The two vertices of a conic, reciprocal focal distances `e + 1` and `e − 1`:
`(m₃ + m₂)/(m₃ − m₂) = e`. -/
theorem alikhanov_conic (e : ℝ) : ((e + 1) + (e - 1)) / ((e + 1) - (e - 1)) = e := by
  have h : (e + 1) - (e - 1) = 2 := by ring
  rw [h]
  ring

/-- Koide-type ratio of the two extreme values: `(1 + 1/e²)/2`. -/
theorem alikhanov_ratio (e : ℝ) (he : e ≠ 0) :
    ((e - 1) ^ 2 + (e + 1) ^ 2) / ((e - 1) + (e + 1)) ^ 2 = (1 + 1 / e ^ 2) / 2 := by
  have h2 : e ^ 2 ≠ 0 := pow_ne_zero 2 he
  have key : (1 + 1 / e ^ 2) / 2 = (e ^ 2 + 1) / (2 * e ^ 2) := by
    field_simp
  rw [key, show (e - 1) + (e + 1) = 2 * e by ring,
    div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero two_ne_zero he)) (mul_ne_zero two_ne_zero h2)]
  ring

/-- It equals `3/4` exactly for `e² = 2`. -/
theorem alikhanov_koide_iff (e : ℝ) (he : e ≠ 0) : (1 + 1 / e ^ 2) / 2 = 3 / 4 ↔ e ^ 2 = 2 := by
  have h2 : e ^ 2 ≠ 0 := pow_ne_zero 2 he
  constructor
  · intro h
    field_simp at h
    linarith
  · intro h
    rw [h]
    norm_num

/-- **Koide's `2/3` and Alikhanov's `3/4` are the same statement**, `e² = 2`. -/
theorem koide_alikhanov_same (e : ℝ) (he : e ≠ 0) :
    (1 + e ^ 2 / 2) / 3 = 2 / 3 ↔ (1 + 1 / e ^ 2) / 2 = 3 / 4 := by
  rw [conic_koide_iff, alikhanov_koide_iff e he]

/-- The extreme values of Brannen's function at Koide's modulus. -/
theorem brannen_range (θ : ℝ) :
    1 - √2 ≤ 1 + √2 * Real.cos θ ∧ 1 + √2 * Real.cos θ ≤ 1 + √2 := by
  have h1 := Real.neg_one_le_cos θ
  have h2 := Real.cos_le_one θ
  have hs : (0 : ℝ) ≤ √2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

/-- `1 ± √2` are the eigenvalues of `[[2,1],[1,0]]` (roots of `λ² − 2λ − 1`). -/
theorem silver_eigen :
    (1 + √2) ^ 2 - 2 * (1 + √2) - 1 = 0 ∧ (1 - √2) ^ 2 - 2 * (1 - √2) - 1 = 0 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor <;> linear_combination h2

/-- The mean value of `[[2,1],[1,0]]` in the state `(cos(θ/2), sin(θ/2))`:
`2c² + 2cs = 1 + cos θ + sin θ`. -/
theorem silver_operator_mean (θ : ℝ) :
    2 * Real.cos (θ / 2) ^ 2 + 2 * Real.cos (θ / 2) * Real.sin (θ / 2) =
      1 + Real.cos θ + Real.sin θ := by
  have hc : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]
    ring_nf
  have hs : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    rw [← Real.sin_two_mul]
    ring_nf
  rw [hc, hs]
  ring

/-- `m₂/m₃ = (√2 − 1)/(√2 + 1) = 3 − 2√2`. -/
theorem silver_mass_ratio : (√2 - 1) / (√2 + 1) = 3 - 2 * √2 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : (√2 : ℝ) + 1 ≠ 0 := by positivity
  rw [div_eq_iff hpos]
  linear_combination 2 * h2

/-- Its square, the ratio of the mass splittings for a massless lightest neutrino:
`(√2 − 1)⁴ = 17 − 12√2`. -/
theorem silver_fourth : (√2 - 1) ^ 4 = 17 - 12 * √2 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (√2 ^ 2 - 4 * √2 + 8) * h2

/-- The same ratio in the figure of `FHQM.KoideSquare`: a side of the inscribed square cuts the
diameter of the unit circle into `1 − cos(π/4)` and `1 + cos(π/4)`. -/
theorem sagitta_ratio : (1 - Real.cos (π / 4)) / (1 + Real.cos (π / 4)) = 3 - 2 * √2 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [Real.cos_pi_div_four]
  have hpos : (1 : ℝ) + √2 / 2 ≠ 0 := by positivity
  rw [div_eq_iff hpos]
  linear_combination h2

/-- The common form of the two relations: the midpoint of the allowed interval `[1/N, 1]`. -/
theorem midpoint_rule (N : ℝ) (hN : N ≠ 0) : (1 / N + 1) / 2 = (N + 1) / (2 * N) := by
  field_simp
  ring

/-! ## One rule for both sectors: every pair of states has transition probability `1/2` -/

/-- The Gram matrix of `N` unit vectors, every pair with squared overlap `1/2` (diagonal `1`,
`N(N − 1)` off-diagonal entries of squared modulus `1/2`): `tr G²/(tr G)² = (N + 1)/(2N)`, the
midpoint rule, for every `N`. `N = 2`: Alikhanov's `3/4`; `N = 3`: Koide's `2/3`. -/
theorem gram_midpoint (N : ℝ) (hN : N ≠ 0) :
    (N + N * (N - 1) * (1 / 2)) / N ^ 2 = (N + 1) / (2 * N) := by
  field_simp
  ring

/-- Two unit vectors with overlap `c`: their Gram matrix `[[1, c],[c, 1]]` (equivalently the sum of
the two projectors) has eigenvalues `1 ± c`, the roots of `λ² − 2λ + (1 − c²)`. -/
theorem gram_two_eigen (c : ℝ) :
    (1 + c) ^ 2 - 2 * (1 + c) + (1 - c ^ 2) = 0 ∧ (1 - c) ^ 2 - 2 * (1 - c) + (1 - c ^ 2) = 0 := by
  constructor <;> ring

/-- For mutually unbiased states, `c = 1/√2`, the ratio of the two eigenvalues is Alikhanov's
`3 − 2√2`: the neutrino masses are the eigenvalues of the sum of the two projectors whose product
gives the charged roots (`dirac_plane_mass`). -/
theorem gram_two_unbiased : (1 - 1 / √2) / (1 + 1 / √2) = 3 - 2 * √2 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : (√2 : ℝ) ≠ 0 := by positivity
  have hpos : (1 : ℝ) + 1 / √2 ≠ 0 := by positivity
  rw [div_eq_iff hpos]
  field_simp
  linear_combination 2 * h2

/-- The same in terms of purity: a density matrix whose (generalized) Bloch vector has squared
length `1/2` has purity `1/N + (1 − 1/N)/2 = (N + 1)/(2N)`. -/
theorem bloch_midpoint (N : ℝ) (hN : N ≠ 0) :
    1 / N + (1 - 1 / N) * (1 / 2) = (N + 1) / (2 * N) := by
  field_simp
  ring

/-- If the squared overlap is `n/10` (eccentricity `e² = 10/n`), Koide's ratio of three roots is
`(n + 5)/(3n)`: `2/3` for `n = 5`, `3/4` for `n = 4`, `8/9` for `n = 3`. -/
theorem overlap_tenths (n : ℝ) (hn : n ≠ 0) : (1 + 10 / n / 2) / 3 = (n + 5) / (3 * n) := by
  field_simp
  ring

end FHQM
