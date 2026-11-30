/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.KoideAiry

/-!
# The lepton elliptic curve and the tetrahedral modular forms

Three real numbers are the same thing as an elliptic curve `y² = (x − e₁)(x − e₂)(x − e₃)` with its
three points of order two. For the square roots of the lepton masses this gives a second place
where the angle of the spectrum is "arc-like": the flux `Φ = 3δ` is read off the `j`-invariant,
`j = 1728 / sin² Φ`, and (numerically, `scripts/koide_bridges.py`) `cos Φ = E₆/E₄^{3/2}` with the
Eisenstein series `E₄`, `E₆` — the functions of Viazovska's proof.

**The Legendre modulus.**
* `brannen_gap_mu_e`, `brannen_gap_tau_e`, `legendre_brannen`:
  `λ = (√m_μ − √m_e)/(√m_τ − √m_e) = sin δ / sin(δ + π/3)`;
* `tan_of_legendre`: `tan δ · (2 − λ) = √3 λ`.

**The `j`-invariant.**
* `jLegendre`, `jRoots`, `jLegendre_eq_jRoots`, `jRoots_affine`: the two standard forms of `j`
  and its invariance under `e ↦ αe + β`;
* `jRoots_cos`, `lepton_j`: for a three-fold symmetric triple `j = 1728 / sin²(3δ)` — the
  degenerate point `m_e = m_μ` is the cusp, the massless electron (`3δ = π/4`) has `j = 2·1728`,
  and `3δ = π/2` is the square lattice `j = 1728`.

**Theta coordinates.** With `a = θ₂⁴`, `c = θ₄⁴` (so `θ₃⁴ = a + c` by Jacobi):
* `eisenstein_jacobi`: `E₄ = (θ₂⁸ + θ₃⁸ + θ₄⁸)/2 = a² + ac + c²`, the norm of the hexagonal lattice;
* `koide_theta_form`: `√(2E₄) + (a + 2c, a − c, −2a − c)` is a Koide triple;
* `theta_legendre`: its Legendre modulus is `a/(a + c) = θ₂⁴/θ₃⁴`, the modular `λ`-function.

No special point is selected: the lepton curve is not a point of complex multiplication
(`scripts/koide_bridges.py`, hypothesis H-CM rejected).

**The element of order three of the binary tetrahedral group.**
* `modA`, `modA_cube`, `modST`, `modST_cube`: `ST = η̄ · [[1, i], [1, −i]]` with
  `η = e^{iπ/12}/√2` (`spinEta`) has `(ST)³ = 1`; its entries have modulus `1/√2` and phase
  `−π/12 = π/4 − π/3`;
* `modA_cycle`: it permutes the spin projectors along the cube axes, `z → x → −y → z`.
This is where the angle `π/12 = 2π/24` lives: `24` is the order of the binary tetrahedral group
(the 24 Hurwitz units, the vertices of the 24-cell). The lepton angle `2/9` is not there.

**The tetrahedral modular forms.** Feruglio's weight-2 forms of level 3 (arXiv:1706.08749) satisfy
`Y₂² + 2 Y₁ Y₃ = 0`, so `(Y₁, Y₂, Y₃) ∝ (1, t, −t²/2)`.
* `level3_conic`, `level3_eigen`: the eigenvalues of the "democratic" matrix `circ(Y₁, Y₃, Y₂)`
  are the values of one quadratic `g(s) = 1 + s − s²/2` at the three points `t, tω, tω²`;
* `conicG_normSq`: `|g(s)|² = (3/8)(|s|² + 2)² · (1 − cos²)`, where `cos` is the cosine of the angle
  between the point `s` of the sphere and a two-fold axis of the tetrahedron: the three moduli are
  the distances from one point of the sphere to the three mutually perpendicular axes;
* `conicG_le`, `conicG_sum`, `conicG_triangle`: hence the largest squared modulus never exceeds
  the sum of the other two — such a matrix cannot describe the charged leptons.
-/

namespace FHQM

open Complex Matrix ComplexConjugate

/-! ## The Legendre modulus of a three-fold symmetric triple -/

theorem brannen_gap_mu_e (δ : ℝ) :
    Real.cos (δ + 4 * Real.pi / 3) - Real.cos (δ + 2 * Real.pi / 3) = √3 * Real.sin δ := by
  rw [Real.cos_add, Real.cos_add, cos_two_pi_div_three, sin_two_pi_div_three,
    cos_four_pi_div_three, sin_four_pi_div_three]
  ring

theorem brannen_gap_tau_e (δ : ℝ) :
    Real.cos δ - Real.cos (δ + 2 * Real.pi / 3) = √3 * Real.sin (δ + Real.pi / 3) := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [Real.cos_add, Real.sin_add, cos_two_pi_div_three, sin_two_pi_div_three,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  linear_combination (-(Real.cos δ) / 2) * h3

/-- The Legendre modulus `λ = (√m_μ − √m_e)/(√m_τ − √m_e)` depends on the angle only. -/
theorem legendre_brannen (a r δ : ℝ) (ha : a ≠ 0) (hr : r ≠ 0) :
    (a * (1 + r * Real.cos (δ + 4 * Real.pi / 3)) - a * (1 + r * Real.cos (δ + 2 * Real.pi / 3))) /
        (a * (1 + r * Real.cos δ) - a * (1 + r * Real.cos (δ + 2 * Real.pi / 3))) =
      Real.sin δ / Real.sin (δ + Real.pi / 3) := by
  have h3 : (√3 : ℝ) ≠ 0 := by positivity
  have hn : a * (1 + r * Real.cos (δ + 4 * Real.pi / 3)) -
      a * (1 + r * Real.cos (δ + 2 * Real.pi / 3)) = a * r * √3 * Real.sin δ := by
    linear_combination (a * r) * brannen_gap_mu_e δ
  have hd : a * (1 + r * Real.cos δ) - a * (1 + r * Real.cos (δ + 2 * Real.pi / 3)) =
      a * r * √3 * Real.sin (δ + Real.pi / 3) := by
    linear_combination (a * r) * brannen_gap_tau_e δ
  rw [hn, hd, mul_div_mul_left _ _ (mul_ne_zero (mul_ne_zero ha hr) h3)]

/-- The angle from the modulus: `tan δ · (2 − λ) = √3 λ`. -/
theorem tan_of_legendre (δ l : ℝ) (hc : Real.cos δ ≠ 0)
    (h : l * Real.sin (δ + Real.pi / 3) = Real.sin δ) : Real.tan δ * (2 - l) = √3 * l := by
  rw [Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three] at h
  rw [Real.tan_eq_sin_div_cos, div_mul_eq_mul_div, div_eq_iff hc]
  linear_combination (-2 : ℝ) * h

/-! ## The `j`-invariant -/

/-- `j` of the curve `y² = x (x − 1) (x − λ)`. -/
noncomputable def jLegendre (l : ℝ) : ℝ := 256 * (1 - l + l ^ 2) ^ 3 / (l ^ 2 * (1 - l) ^ 2)

/-- `j` of the curve `y² = (x − e₁)(x − e₂)(x − e₃)` through the differences of the roots. -/
noncomputable def jRoots (e₁ e₂ e₃ : ℝ) : ℝ :=
  32 * ((e₁ - e₂) ^ 2 + (e₂ - e₃) ^ 2 + (e₃ - e₁) ^ 2) ^ 3 /
    ((e₁ - e₂) ^ 2 * (e₂ - e₃) ^ 2 * (e₃ - e₁) ^ 2)

theorem jLegendre_eq_jRoots (e₁ e₂ e₃ : ℝ) (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₁₃ : e₁ ≠ e₃) :
    jLegendre ((e₂ - e₃) / (e₁ - e₃)) = jRoots e₁ e₂ e₃ := by
  have a : e₁ - e₂ ≠ 0 := sub_ne_zero.2 h₁₂
  have b : e₂ - e₃ ≠ 0 := sub_ne_zero.2 h₂₃
  have c : e₁ - e₃ ≠ 0 := sub_ne_zero.2 h₁₃
  have c' : e₃ - e₁ ≠ 0 := sub_ne_zero.2 (Ne.symm h₁₃)
  have hl : 1 - (e₂ - e₃) / (e₁ - e₃) = (e₁ - e₂) / (e₁ - e₃) := by field_simp; ring
  unfold jLegendre jRoots
  rw [hl]
  field_simp
  ring

theorem jRoots_affine (a b e₁ e₂ e₃ : ℝ) (ha : a ≠ 0) :
    jRoots (a * e₁ + b) (a * e₂ + b) (a * e₃ + b) = jRoots e₁ e₂ e₃ := by
  unfold jRoots
  have h1 : a * e₁ + b - (a * e₂ + b) = a * (e₁ - e₂) := by ring
  have h2 : a * e₂ + b - (a * e₃ + b) = a * (e₂ - e₃) := by ring
  have h3 : a * e₃ + b - (a * e₁ + b) = a * (e₃ - e₁) := by ring
  rw [h1, h2, h3]
  have hn : 32 * ((a * (e₁ - e₂)) ^ 2 + (a * (e₂ - e₃)) ^ 2 + (a * (e₃ - e₁)) ^ 2) ^ 3 =
      a ^ 6 * (32 * ((e₁ - e₂) ^ 2 + (e₂ - e₃) ^ 2 + (e₃ - e₁) ^ 2) ^ 3) := by ring
  have hd : (a * (e₁ - e₂)) ^ 2 * (a * (e₂ - e₃)) ^ 2 * (a * (e₃ - e₁)) ^ 2 =
      a ^ 6 * ((e₁ - e₂) ^ 2 * (e₂ - e₃) ^ 2 * (e₃ - e₁) ^ 2) := by ring
  rw [hn, hd, mul_div_mul_left _ _ (pow_ne_zero 6 ha)]

theorem jRoots_aux (s c r : ℝ) (h3 : r ^ 2 = 3) (hcs : s ^ 2 + c ^ 2 = 1) :
    jRoots c (c * (-1 / 2) - s * (r / 2)) (c * (-1 / 2) - s * -(r / 2)) =
      1728 / (3 * s - 4 * s ^ 3) ^ 2 := by
  have hnum : (c - (c * (-1 / 2) - s * (r / 2))) ^ 2 +
      (c * (-1 / 2) - s * (r / 2) - (c * (-1 / 2) - s * -(r / 2))) ^ 2 +
      (c * (-1 / 2) - s * -(r / 2) - c) ^ 2 = 9 / 2 := by
    linear_combination (3 / 2 * s ^ 2) * h3 + (9 / 2 : ℝ) * hcs
  have hP : (c - (c * (-1 / 2) - s * (r / 2))) *
      (c * (-1 / 2) - s * (r / 2) - (c * (-1 / 2) - s * -(r / 2))) *
      (c * (-1 / 2) - s * -(r / 2) - c) = 3 * r / 4 * (3 * s - 4 * s ^ 3) := by
    linear_combination (-(r / 4) * s ^ 3) * h3 + (9 * r / 4 * s) * hcs
  have hden : (c - (c * (-1 / 2) - s * (r / 2))) ^ 2 *
      (c * (-1 / 2) - s * (r / 2) - (c * (-1 / 2) - s * -(r / 2))) ^ 2 *
      (c * (-1 / 2) - s * -(r / 2) - c) ^ 2 = 27 / 16 * (3 * s - 4 * s ^ 3) ^ 2 := by
    have hsq : (c - (c * (-1 / 2) - s * (r / 2))) ^ 2 *
        (c * (-1 / 2) - s * (r / 2) - (c * (-1 / 2) - s * -(r / 2))) ^ 2 *
        (c * (-1 / 2) - s * -(r / 2) - c) ^ 2 =
        ((c - (c * (-1 / 2) - s * (r / 2))) *
          (c * (-1 / 2) - s * (r / 2) - (c * (-1 / 2) - s * -(r / 2))) *
          (c * (-1 / 2) - s * -(r / 2) - c)) ^ 2 := by ring
    rw [hsq, hP]
    linear_combination (9 / 16 * (3 * s - 4 * s ^ 3) ^ 2) * h3
  unfold jRoots
  rw [hnum, hden, div_mul_eq_div_div]
  norm_num

/-- For a three-fold symmetric triple, `j = 1728 / sin²(3δ)`. -/
theorem jRoots_cos (δ : ℝ) :
    jRoots (Real.cos δ) (Real.cos (δ + 2 * Real.pi / 3)) (Real.cos (δ + 4 * Real.pi / 3)) =
      1728 / Real.sin (3 * δ) ^ 2 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [Real.cos_add, Real.cos_add, cos_two_pi_div_three, sin_two_pi_div_three,
    cos_four_pi_div_three, sin_four_pi_div_three, Real.sin_three_mul]
  exact jRoots_aux (Real.sin δ) (Real.cos δ) √3 h3 (Real.sin_sq_add_cos_sq δ)

/-- The `j`-invariant of the lepton curve: `1728 / sin² Φ` with the flux `Φ = 3δ`. -/
theorem lepton_j (a δ : ℝ) (ha : a ≠ 0) :
    jRoots (a * (1 + √2 * Real.cos δ)) (a * (1 + √2 * Real.cos (δ + 2 * Real.pi / 3)))
        (a * (1 + √2 * Real.cos (δ + 4 * Real.pi / 3))) = 1728 / Real.sin (3 * δ) ^ 2 := by
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  calc jRoots (a * (1 + √2 * Real.cos δ)) (a * (1 + √2 * Real.cos (δ + 2 * Real.pi / 3)))
        (a * (1 + √2 * Real.cos (δ + 4 * Real.pi / 3)))
      = jRoots (a * √2 * Real.cos δ + a) (a * √2 * Real.cos (δ + 2 * Real.pi / 3) + a)
          (a * √2 * Real.cos (δ + 4 * Real.pi / 3) + a) := by congr 1 <;> ring
    _ = jRoots (Real.cos δ) (Real.cos (δ + 2 * Real.pi / 3)) (Real.cos (δ + 4 * Real.pi / 3)) :=
        jRoots_affine _ _ _ _ _ (mul_ne_zero ha h2)
    _ = 1728 / Real.sin (3 * δ) ^ 2 := jRoots_cos δ

/-! ## Theta coordinates -/

/-- Jacobi's `θ₃⁴ = θ₂⁴ + θ₄⁴` turns `E₄ = (θ₂⁸ + θ₃⁸ + θ₄⁸)/2` into the hexagonal norm. -/
theorem eisenstein_jacobi (a c : ℝ) :
    (a ^ 2 + (a + c) ^ 2 + c ^ 2) / 2 = a ^ 2 + a * c + c ^ 2 := by ring

/-- A Koide triple in theta coordinates: `s² = 2 E₄ = 2 (a² + ac + c²)`. -/
theorem koide_theta_form (a c s : ℝ) (hs : s ^ 2 = 2 * (a ^ 2 + a * c + c ^ 2)) (h0 : s ≠ 0) :
    koideQ (s + (a + 2 * c)) (s + (a - c)) (s - (2 * a + c)) = 2 / 3 := by
  have hsum : s + (a + 2 * c) + (s + (a - c)) + (s - (2 * a + c)) = 3 * s := by ring
  rw [koideQ, hsum, div_eq_iff (pow_ne_zero 2 (mul_ne_zero (by norm_num) h0))]
  linear_combination (-3 : ℝ) * hs

/-- Its Legendre modulus is the modular `λ = θ₂⁴/θ₃⁴`. -/
theorem theta_legendre (a c s : ℝ) :
    ((s + (a - c)) - (s - (2 * a + c))) / ((s + (a + 2 * c)) - (s - (2 * a + c))) =
      a / (a + c) := by
  have hn : (s + (a - c)) - (s - (2 * a + c)) = 3 * a := by ring
  have hd : (s + (a + 2 * c)) - (s - (2 * a + c)) = 3 * (a + c) := by ring
  rw [hn, hd, mul_div_mul_left _ _ (by norm_num : (3 : ℝ) ≠ 0)]

/-! ## The element of order three of the binary tetrahedral group -/

/-- The modular matrix `ST` of `SU(2)` at level one, up to the scalar `η̄`. -/
def modA : Matrix (Fin 2) (Fin 2) ℂ := !![1, I; 1, -I]

theorem modA_cube : modA * modA * modA = !![2 + 2 * I, 0; 0, 2 + 2 * I] := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [modA, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- `ST = η̄ · [[1, i], [1, −i]]`, entries `e^{−iπ/12}/√2 · (1, i, 1, −i)`. -/
noncomputable def modST : Matrix (Fin 2) (Fin 2) ℂ := conj spinEta • modA

theorem conj_spinEta_cube : conj spinEta * conj spinEta * conj spinEta = ⟨1 / 4, -(1 / 4)⟩ := by
  have h : conj spinEta ^ 3 = ⟨1 / 4, -(1 / 4)⟩ := by
    rw [← map_pow, spinEta_cube]
    apply Complex.ext <;> simp
  rw [← h]; ring

theorem smul_mat_cube {n : ℕ} (z : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (z • A) * (z • A) * (z • A) = (z * z * z) • (A * A * A) := by
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_assoc]

/-- `(ST)³ = 1`. -/
theorem modST_cube : modST * modST * modST = 1 := by
  rw [modST, smul_mat_cube, conj_spinEta_cube, modA_cube]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Matrix.smul_apply] <;> norm_num

/-- It permutes the three cube axes of the spin: `z → x → −y → z`. -/
theorem modA_cycle :
    modA * spinProj (0, 0, 1) * modAᴴ = (2 : ℂ) • spinProj (1, 0, 0) ∧
      modA * spinProj (1, 0, 0) * modAᴴ = (2 : ℂ) • spinProj (0, -1, 0) ∧
      modA * spinProj (0, -1, 0) * modAᴴ = (2 : ℂ) • spinProj (0, 0, 1) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i j
     fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
       simp [modA, spinProj, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
         Matrix.smul_apply] <;> norm_num)

/-! ## The tetrahedral modular forms: one point and three axes -/

/-- The quadratic whose values at `t, tω, tω²` are the eigenvalues of `circ(Y₁, Y₃, Y₂)`. -/
noncomputable def conicG (s : ℂ) : ℂ := 1 + s - s ^ 2 / 2

/-- `(Y₁, Y₂, Y₃) = (1, t, −t²/2)` solves `Y₂² + 2 Y₁ Y₃ = 0`. -/
theorem level3_conic (t : ℂ) : t ^ 2 + 2 * 1 * (-(t ^ 2) / 2) = 0 := by ring

theorem level3_eigen (t : ℂ) :
    1 + -(t ^ 2) / 2 + t = conicG t ∧
      1 + -(t ^ 2) / 2 * omega + t * omega ^ 2 = conicG (t * omega ^ 2) ∧
      1 + -(t ^ 2) / 2 * omega ^ 2 + t * omega = conicG (t * omega) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [conicG]; ring
  · simp only [conicG]; linear_combination (t ^ 2 * omega / 2) * omega_cube
  · simp only [conicG]; ring

/-- `|g(s)|²` for `s = x + iy`: `(3/8)(|s|² + 2)²` minus the square of the projection on an axis. -/
theorem conicG_normSq (x y : ℝ) :
    Complex.normSq (conicG ⟨x, y⟩) =
      (3 * (x ^ 2 + y ^ 2 + 2) ^ 2 - (x ^ 2 + y ^ 2 + 4 * x - 2) ^ 2) / 8 := by
  have h : conicG ⟨x, y⟩ = ⟨1 + x - (x ^ 2 - y ^ 2) / 2, y - x * y⟩ := by
    apply Complex.ext <;> simp [conicG, pow_two]
    ring
  rw [h, Complex.normSq_mk]
  ring

theorem conicG_le (x y : ℝ) :
    Complex.normSq (conicG ⟨x, y⟩) ≤ 3 / 8 * (x ^ 2 + y ^ 2 + 2) ^ 2 := by
  rw [conicG_normSq]
  nlinarith [sq_nonneg (x ^ 2 + y ^ 2 + 4 * x - 2)]

/-- The three squared moduli add up to twice the bound. -/
theorem conicG_sum (x y : ℝ) :
    Complex.normSq (conicG ⟨x, y⟩) + Complex.normSq (conicG (⟨x, y⟩ * omega)) +
      Complex.normSq (conicG (⟨x, y⟩ * omega ^ 2)) = 3 / 4 * (x ^ 2 + y ^ 2 + 2) ^ 2 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e1 : (⟨x, y⟩ : ℂ) * omega = ⟨-x / 2 - √3 / 2 * y, √3 / 2 * x - y / 2⟩ := by
    apply Complex.ext <;> simp [omega] <;> ring
  have e2 : (⟨x, y⟩ : ℂ) * omega ^ 2 = ⟨-x / 2 + √3 / 2 * y, -(√3 / 2 * x) - y / 2⟩ := by
    rw [omega_sq_eq]
    apply Complex.ext <;> simp <;> ring
  have u1 : (-x / 2 - √3 / 2 * y) ^ 2 + (√3 / 2 * x - y / 2) ^ 2 = x ^ 2 + y ^ 2 := by
    linear_combination ((x ^ 2 + y ^ 2) / 4) * h3
  have u2 : (-x / 2 + √3 / 2 * y) ^ 2 + (-(√3 / 2 * x) - y / 2) ^ 2 = x ^ 2 + y ^ 2 := by
    linear_combination ((x ^ 2 + y ^ 2) / 4) * h3
  rw [e1, e2, conicG_normSq, conicG_normSq, conicG_normSq, u1, u2]
  linear_combination (-(y ^ 2)) * h3

/-- The largest squared modulus never exceeds the sum of the other two. -/
theorem conicG_triangle (x y : ℝ) :
    Complex.normSq (conicG ⟨x, y⟩) ≤
      Complex.normSq (conicG (⟨x, y⟩ * omega)) + Complex.normSq (conicG (⟨x, y⟩ * omega ^ 2)) := by
  have h1 := conicG_le x y
  have h2 := conicG_sum x y
  linarith

end FHQM
