/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.FlavourNoether
import FHQM.KoideFlux
import FHQM.KoideMatrix

/-!
# The Koide parametrization is the three-fold rotation of the cube

`cubeT` (module `FlavourAxes`) is the rotation of the cube by 120° about the diagonal `(1,1,1)`;
it is the residual symmetry of the charged leptons in the cube mixing patterns. Here the same
rotation is written as a matrix `cycP` and the following is proved.

**Which matrices respect the rotation.**
* `cycP_cubeT`: `cycP` acts on coordinates exactly as `cubeT`; `cycP_pow_three`: its cube is `1`;
* `commute_cycP_iff`: a matrix commutes with `cycP` iff it is a circulant
  `circ a b c = a·1 + b·P + c·P²` (`circ_eq`).

**Its states and charges.**
* `omega`: the cube root of unity `ω = -1/2 + (√3/2) i`; `omega_cube`, `omega_sq_add`;
* `cycP_eigen`: `(1, w, w²)` is an eigenvector of `cycP` with eigenvalue `w` for every cube root of
  unity — the three generations carry the three charges `1, ω, ω²`;
* `generation_orthogonal`: states with different charges are orthogonal (the selection rule of
  `FlavourNoether`, written out);
* `circ_eigen`: the same vectors are eigenvectors of every circulant, with eigenvalue
  `a + b w + c w²`.

**The spectrum is the Koide (Brannen) form.** For the Hermitian circulant with
`b = s + i t`, `c = s - i t`:
* `herm_circ_axis`, `herm_circ_omega`, `herm_circ_omega_sq`: the eigenvalues are `a + 2s` (the
  state on the axis, charge `1`) and `a - s ∓ √3 t` (charges `ω`, `ω²`);
* `circ_spectrum_angle`: with `s = r cos δ`, `t = r sin δ` these are `a + 2r cos(δ + 2πk/3)`;
* `circ_any_spectrum`, `herm_circ_any_spectrum`: any three numbers occur as the spectrum — the
  symmetry fixes the eigenvectors and puts no constraint at all on the eigenvalues;
* `koideQ_circ`, `circ_koide_iff`: `Q = (1 + 2(s²+t²)/a²)/3`, so `Q = 2/3 ⇔ a² = 2(s² + t²)`;
* `circ_trace`, `circ_sq_trace`, `circ_koide_trace`, `trace_sq_split`: in invariant form the Koide
  condition is `3 tr X² = 2 (tr X)²`, i.e. the multiple of the identity and the traceless part of
  `X` have equal weight;
* `circ_det`: `det = a³ + b³ + c³ - 3abc`, the only place where the phase `3δ` (the flux of
  `KoideFlux`) enters.

**The rotation that exchanges the two tetrahedra.** `cubeR = cubeS ∘ cubeU` is the two-fold
rotation about the edge axis `(0,1,-1)`, perpendicular to the diagonal.
* `cubeR_parity`: it exchanges the two tetrahedra of the star; `cubeR_flips_diagonal`;
* `cubeR_conj_cubeT`, `matR_conj_cycP`: it turns the 120° rotation into its inverse;
* `matR_conj_circ`, `herm_circ_reflect`: on a circulant it swaps `b` and `c`, i.e. `t ↦ -t`;
* `herm_circ_reflect_iff`, `mu_tau_degenerate_iff`, `mu_tau_splitting`: a circulant invariant under
  it has `t = 0` and two equal eigenvalues; the splitting of the two charged states is `2√3·t`.

**The light state on the axis.**
* `koide_massless_axis`, `koide_massless_ratio`: if the axis state is massless and the Koide
  condition holds then `|t| = a/2 = |s|` and the other two eigenvalues are in the ratio `2 + √3`;
* `axis_mass_near_boundary`: at angular distance `ε` from that point the axis eigenvalue is
  `1 - cos ε + sin ε ≈ ε` in units of `a`.

Nothing here fixes `a² = 2(s² + t²)` or the angle: the symmetry gives the form of the spectrum
only. A mechanism from the literature for the first condition is in `KoidePotential`.
-/

namespace FHQM

open Complex Matrix

/-- Matrix of the three-fold rotation `cubeT`: `(x, y, z) ↦ (y, z, x)`. -/
def cycP : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 0, 0, 1; 1, 0, 0]

/-- The circulant matrix `a·1 + b·P + c·P²`. -/
def circ (a b c : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := !![a, b, c; c, a, b; b, c, a]

/-! ### Matrices that respect the rotation -/

theorem cycP_mulVec (x y z : ℂ) : cycP *ᵥ ![x, y, z] = ![y, z, x] := by
  ext i
  fin_cases i <;> simp [cycP, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- `cycP` is the matrix of `cubeT`. -/
theorem cycP_cubeT (v : ℝ × ℝ × ℝ) :
    cycP *ᵥ ![(v.1 : ℂ), (v.2.1 : ℂ), (v.2.2 : ℂ)] =
      ![((cubeT v).1 : ℂ), ((cubeT v).2.1 : ℂ), ((cubeT v).2.2 : ℂ)] := by
  rw [cycP_mulVec]; rfl

theorem cycP_pow_three : cycP * cycP * cycP = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cycP, Matrix.mul_apply, Fin.sum_univ_three]

theorem circ_eq (a b c : ℂ) :
    circ a b c = a • (1 : Matrix (Fin 3) (Fin 3) ℂ) + b • cycP + c • (cycP * cycP) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [circ, cycP]

theorem circ_commute (a b c : ℂ) : circ a b c * cycP = cycP * circ a b c := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [circ, cycP, Matrix.mul_apply, Fin.sum_univ_three]

/-- A matrix commutes with the three-fold rotation iff it is a circulant. -/
theorem commute_cycP_iff (M : Matrix (Fin 3) (Fin 3) ℂ) :
    M * cycP = cycP * M ↔ M = circ (M 0 0) (M 0 1) (M 0 2) := by
  constructor
  · intro h
    have e (i j : Fin 3) := congrFun (congrFun h i) j
    have e00 := e 0 0
    have e01 := e 0 1
    have e02 := e 0 2
    have e10 := e 1 0
    have e11 := e 1 1
    have e12 := e 1 2
    have e20 := e 2 0
    have e21 := e 2 1
    have e22 := e 2 2
    simp [cycP, Matrix.mul_apply, Fin.sum_univ_three] at e00 e01 e02 e10 e11 e12 e20 e21 e22
    ext i j
    fin_cases i <;> fin_cases j <;> simp [circ] <;> simp_all
  · intro h
    rw [h]
    exact circ_commute _ _ _

/-- Characteristic polynomial of the three-fold rotation: its charges are the cube roots of
unity. -/
theorem cycP_charpoly (x : ℂ) :
    (x • (1 : Matrix (Fin 3) (Fin 3) ℂ) - cycP).det = x ^ 3 - 1 := by
  rw [Matrix.det_fin_three]
  simp [cycP]
  ring

/-! ### The three charges -/

/-- The primitive cube root of unity `ω = -1/2 + (√3/2) i`. -/
noncomputable def omega : ℂ := ⟨-1 / 2, √3 / 2⟩

theorem omega_sq_add : omega ^ 2 + omega + 1 = 0 := by
  have h3 : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [omega, pow_two] <;> nlinarith [h3]

theorem omega_cube : omega ^ 3 = 1 := by
  linear_combination (omega - 1) * omega_sq_add

theorem omega_sq_cube : (omega ^ 2) ^ 3 = 1 := by
  linear_combination (omega ^ 3 + 1) * omega_cube

theorem omega_sq_sq : (omega ^ 2) ^ 2 = omega := by
  linear_combination omega * omega_cube

theorem omega_sq_eq : omega ^ 2 = ⟨-1 / 2, -(√3 / 2)⟩ := by
  have h3 : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [omega, pow_two] <;> nlinarith [h3]

theorem omega_ne_one : omega ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  simp [omega] at this
  norm_num at this

/-- `(1, w, w²)` has charge `w` under the three-fold rotation. -/
theorem cycP_eigen (w : ℂ) (hw : w ^ 3 = 1) : cycP *ᵥ ![1, w, w ^ 2] = w • ![1, w, w ^ 2] := by
  ext i
  fin_cases i <;> simp [cycP, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ring
  · linear_combination -hw

/-- States with different charges are orthogonal. The complex conjugate of `(1, ω, ω²)` is
`(1, ω², ω)`. -/
theorem generation_orthogonal :
    ![(1 : ℂ), 1, 1] ⬝ᵥ ![1, omega, omega ^ 2] = 0 ∧
      ![(1 : ℂ), 1, 1] ⬝ᵥ ![1, omega ^ 2, omega] = 0 ∧
      ![1, omega ^ 2, omega] ⬝ᵥ ![1, omega ^ 2, omega] = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [dotProduct, Fin.sum_univ_three]
  · linear_combination omega_sq_add
  · linear_combination omega_sq_add
  · linear_combination omega * omega_cube + omega_sq_add

/-- Every circulant has the same eigenvectors, with eigenvalue `a + b w + c w²`. -/
theorem circ_eigen (a b c w : ℂ) (hw : w ^ 3 = 1) :
    circ a b c *ᵥ ![1, w, w ^ 2] = (a + b * w + c * w ^ 2) • ![1, w, w ^ 2] := by
  ext i
  fin_cases i <;> simp [circ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · linear_combination (-c) * hw
  · linear_combination (-(b + c * w)) * hw

/-! ### The spectrum of a Hermitian circulant -/

theorem herm_eigenvalue_omega (a s t : ℝ) :
    (a : ℂ) + (s + t * I) * omega + (s - t * I) * omega ^ 2 = ((a - s - √3 * t : ℝ) : ℂ) := by
  have h3 : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp [omega, pow_two]
    linear_combination (-s / 4) * h3
  · simp [omega, pow_two]
    linear_combination (t / 4) * h3

theorem herm_eigenvalue_omega_sq (a s t : ℝ) :
    (a : ℂ) + (s + t * I) * omega ^ 2 + (s - t * I) * (omega ^ 2) ^ 2 =
      ((a - s + √3 * t : ℝ) : ℂ) := by
  have h3 : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [omega_sq_sq]
  apply Complex.ext
  · simp [omega, pow_two]
    linear_combination (-s / 4) * h3
  · simp [omega, pow_two]
    linear_combination (-t / 4) * h3

/-- The state on the axis `(1,1,1)` (charge `1`) has eigenvalue `a + 2s`. -/
theorem herm_circ_axis (a s t : ℝ) :
    circ a (s + t * I) (s - t * I) *ᵥ ![1, 1, 1] = ((a + 2 * s : ℝ) : ℂ) • ![1, 1, 1] := by
  ext i
  fin_cases i <;> simp [circ, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- The state of charge `ω` has eigenvalue `a - s - √3 t`. -/
theorem herm_circ_omega (a s t : ℝ) :
    circ a (s + t * I) (s - t * I) *ᵥ ![1, omega, omega ^ 2] =
      ((a - s - √3 * t : ℝ) : ℂ) • ![1, omega, omega ^ 2] := by
  rw [circ_eigen _ _ _ _ omega_cube, herm_eigenvalue_omega]

/-- The state of charge `ω²` has eigenvalue `a - s + √3 t`. -/
theorem herm_circ_omega_sq (a s t : ℝ) :
    circ a (s + t * I) (s - t * I) *ᵥ ![1, omega ^ 2, (omega ^ 2) ^ 2] =
      ((a - s + √3 * t : ℝ) : ℂ) • ![1, omega ^ 2, (omega ^ 2) ^ 2] := by
  rw [circ_eigen _ _ _ _ omega_sq_cube, herm_eigenvalue_omega_sq]

/-- With `s = r cos δ`, `t = r sin δ` the spectrum is the Brannen form
`a + 2r cos(δ + 2πk/3)`. -/
theorem circ_spectrum_angle (a r δ : ℝ) :
    a - r * Real.cos δ - √3 * (r * Real.sin δ) = a + 2 * r * Real.cos (δ + 2 * Real.pi / 3) ∧
    a - r * Real.cos δ + √3 * (r * Real.sin δ) = a + 2 * r * Real.cos (δ + 4 * Real.pi / 3) := by
  rw [Real.cos_add, Real.cos_add, cos_two_pi_div_three, sin_two_pi_div_three,
    cos_four_pi_div_three, sin_four_pi_div_three]
  constructor <;> ring

/-- The symmetry puts no constraint on the eigenvalues: any three numbers are the spectrum of a
circulant (the inverse discrete Fourier transform). -/
theorem circ_any_spectrum (l0 l1 l2 : ℂ) :
    ∃ a b c : ℂ, a + b * 1 + c * 1 ^ 2 = l0 ∧ a + b * omega + c * omega ^ 2 = l1 ∧
      a + b * omega ^ 2 + c * (omega ^ 2) ^ 2 = l2 := by
  refine ⟨(l0 + l1 + l2) / 3, (l0 + omega ^ 2 * l1 + omega * l2) / 3,
    (l0 + omega * l1 + omega ^ 2 * l2) / 3, ?_, ?_, ?_⟩
  · linear_combination ((l1 + l2) / 3) * omega_sq_add
  · linear_combination (l0 / 3 + l2 / 3) * omega_sq_add +
      (2 * l1 / 3 + l2 * omega / 3) * omega_cube
  · linear_combination (l0 / 3 + l1 / 3) * omega_sq_add +
      (l0 * omega / 3 + l1 * (omega + omega ^ 2) / 3 + l2 * (omega ^ 3 + 2) / 3) * omega_cube

/-- The same for a Hermitian circulant: any three real numbers are its spectrum. In particular
the three-fold symmetry alone says nothing about the masses. -/
theorem herm_circ_any_spectrum (x0 x1 x2 : ℝ) :
    ∃ a s t : ℝ, a + 2 * s = x0 ∧ a - s - √3 * t = x1 ∧ a - s + √3 * t = x2 := by
  have h3 : (√3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨(x0 + x1 + x2) / 3, (2 * x0 - x1 - x2) / 6, (x2 - x1) / (2 * √3), ?_, ?_, ?_⟩
  · ring
  · field_simp; ring
  · field_simp; ring

/-! ### The Koide condition -/

theorem koideQ_circ (a s t : ℝ) (ha : a ≠ 0) :
    koideQ (a + 2 * s) (a - s - √3 * t) (a - s + √3 * t) =
      (1 + 2 * (s ^ 2 + t ^ 2) / a ^ 2) / 3 := by
  have hr : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsum : a + 2 * s + (a - s - √3 * t) + (a - s + √3 * t) = 3 * a := by ring
  have h9 : (3 * a) ^ 2 ≠ 0 := by positivity
  have ha2 : a ^ 2 ≠ 0 := by positivity
  rw [koideQ, hsum, div_eq_iff h9]
  field_simp
  linear_combination (2 * t ^ 2) * hr

/-- For the spectrum of a Hermitian circulant, `Q = 2/3` iff `a² = 2 (s² + t²)`. -/
theorem circ_koide_iff (a s t : ℝ) (ha : a ≠ 0) :
    koideQ (a + 2 * s) (a - s - √3 * t) (a - s + √3 * t) = 2 / 3 ↔
      a ^ 2 = 2 * (s ^ 2 + t ^ 2) := by
  have ha2 : a ^ 2 ≠ 0 := by positivity
  rw [koideQ_circ a s t ha]
  constructor
  · intro h
    have : 2 * (s ^ 2 + t ^ 2) / a ^ 2 = 1 := by linarith
    rw [div_eq_one_iff_eq ha2] at this
    exact this.symm
  · intro h
    rw [← h, div_self ha2]
    norm_num

theorem circ_trace (a b c : ℂ) : (circ a b c).trace = 3 * a := by
  simp [circ, Matrix.trace_fin_three]
  ring

theorem circ_sq_trace (a b c : ℂ) :
    (circ a b c * circ a b c).trace = 3 * a ^ 2 + 6 * b * c := by
  simp [circ, Matrix.trace_fin_three]
  ring

/-- The Koide condition in invariant form: `3 tr X² = 2 (tr X)²`. -/
theorem circ_koide_trace (a b c : ℂ) :
    3 * (circ a b c * circ a b c).trace = 2 * (circ a b c).trace ^ 2 ↔ a ^ 2 = 2 * b * c := by
  rw [circ_sq_trace, circ_trace]
  constructor
  · intro h
    linear_combination (-1 / 9 : ℂ) * h
  · intro h
    linear_combination (-9 : ℂ) * h

/-- `tr X²` is the sum of the weight of the multiple of the identity and the weight of the
traceless part. The Koide condition says the two are equal. -/
theorem trace_sq_split (X : Matrix (Fin 3) (Fin 3) ℂ) :
    (X * X).trace = X.trace ^ 2 / 3 +
      ((X - (X.trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
        (X - (X.trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ))).trace := by
  simp [Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three]
  ring

/-- The determinant of a circulant; for `b = r e^{iδ}`, `c = r e^{-iδ}` it is
`a³ - 3 a r² + 2 r³ cos 3δ`. -/
theorem circ_det (a b c : ℂ) : (circ a b c).det = a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c := by
  rw [Matrix.det_fin_three]
  simp [circ]
  ring

/-! ### The rotation that exchanges the two tetrahedra -/

/-- The two-fold rotation about the edge axis `(0, 1, -1)`. -/
def cubeR (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (-v.1, -v.2.2, -v.2.1)

theorem cubeR_eq (v : ℝ × ℝ × ℝ) : cubeR v = cubeS (cubeU v) := rfl

theorem cubeR_eq' (v : ℝ × ℝ × ℝ) : cubeR v = cubeU (cubeS v) := rfl

theorem cubeR_cubeR (v : ℝ × ℝ × ℝ) : cubeR (cubeR v) = v := by
  simp [cubeR]

theorem cubeR_axis : cubeR (0, 1, -1) = (0, 1, -1) := by
  simp [cubeR]

/-- The axis of `cubeR` is perpendicular to the diagonal, which it reverses. -/
theorem cubeR_flips_diagonal : cubeR (1, 1, 1) = (-1, -1, -1) := by
  simp [cubeR]

/-- `cubeR` exchanges the two tetrahedra of the star. -/
theorem cubeR_parity (v : ℝ × ℝ × ℝ) : parity3 (cubeR v) = -parity3 v := by
  simp only [parity3, cubeR]; ring

/-- `cubeR` turns the 120° rotation into its inverse. -/
theorem cubeR_conj_cubeT (v : ℝ × ℝ × ℝ) : cubeR (cubeT (cubeR v)) = cubeT (cubeT v) := by
  simp [cubeR, cubeT]

/-- Matrix of `cubeR`. -/
def matR : Matrix (Fin 3) (Fin 3) ℂ := !![-1, 0, 0; 0, 0, -1; 0, -1, 0]

theorem matR_mulVec (x y z : ℂ) : matR *ᵥ ![x, y, z] = ![-x, -z, -y] := by
  ext i
  fin_cases i <;> simp [matR, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem matR_sq : matR * matR = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matR, Matrix.mul_apply, Fin.sum_univ_three]

/-- Its charges are `1, -1, -1`. -/
theorem matR_charpoly (x : ℂ) :
    (x • (1 : Matrix (Fin 3) (Fin 3) ℂ) - matR).det = (x - 1) * (x + 1) ^ 2 := by
  rw [Matrix.det_fin_three]
  simp [matR]
  ring

theorem matR_conj_cycP : matR * cycP * matR = cycP * cycP := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matR, cycP, Matrix.mul_apply, Fin.sum_univ_three]

/-- On a circulant the exchange of the tetrahedra swaps the coefficients of `P` and `P²`. -/
theorem matR_conj_circ (a b c : ℂ) : matR * circ a b c * matR = circ a c b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matR, circ, Matrix.mul_apply, Fin.sum_univ_three]

theorem circ_reflect_iff (a b c : ℂ) : matR * circ a b c * matR = circ a b c ↔ b = c := by
  rw [matR_conj_circ]
  constructor
  · intro h
    have := congrFun (congrFun h 0) 2
    simpa [circ] using this
  · intro h
    rw [h]

/-- For a Hermitian circulant the exchange of the tetrahedra is `t ↦ -t`: it reverses the flux. -/
theorem herm_circ_reflect (a s t : ℝ) :
    matR * circ a (s + t * I) (s - t * I) * matR =
      circ a (s + (-t : ℝ) * I) (s - (-t : ℝ) * I) := by
  rw [matR_conj_circ]
  push_cast
  ring_nf

/-- A Hermitian circulant is invariant under the exchange of the tetrahedra iff `t = 0`. -/
theorem herm_circ_reflect_iff (a s t : ℝ) :
    matR * circ a (s + t * I) (s - t * I) * matR = circ a (s + t * I) (s - t * I) ↔ t = 0 := by
  rw [circ_reflect_iff]
  constructor
  · intro h
    have h2 : (2 * (t : ℂ)) * I = 0 := by linear_combination h
    have := congrArg Complex.im h2
    simpa using this
  · intro h
    rw [h]
    simp

/-- The splitting of the two charged states is `2√3·t`. -/
theorem mu_tau_splitting (a s t : ℝ) : (a - s + √3 * t) - (a - s - √3 * t) = 2 * √3 * t := by
  ring

/-- The two charged states are degenerate iff `t = 0`. -/
theorem mu_tau_degenerate_iff (a s t : ℝ) : a - s - √3 * t = a - s + √3 * t ↔ t = 0 := by
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · intro h
    have : √3 * t = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' h3.ne'
    · exact h'
  · intro h
    rw [h]; ring

/-! ### The light state on the axis -/

/-- If the axis state is massless and the Koide condition holds, then `t² = a²/4 = s²`. -/
theorem koide_massless_axis (a s t : ℝ) (h0 : a + 2 * s = 0)
    (hK : a ^ 2 = 2 * (s ^ 2 + t ^ 2)) : t ^ 2 = a ^ 2 / 4 := by
  have hs : s = -a / 2 := by linarith
  subst hs
  linarith [hK]

/-- ... and the other two eigenvalues are in the ratio `2 + √3` (masses: `7 + 4√3 ≈ 13.9`). -/
theorem koide_massless_ratio (a s t : ℝ) (ha : 0 < a) (ht : 0 < t) (h0 : a + 2 * s = 0)
    (hK : a ^ 2 = 2 * (s ^ 2 + t ^ 2)) :
    a - s + √3 * t = (2 + √3) * (a - s - √3 * t) := by
  have hr : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ht2 := koide_massless_axis a s t h0 hK
  have hta : t = a / 2 := by
    have : (t - a / 2) * (t + a / 2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have hs : s = -a / 2 := by linarith
  subst hs hta
  linear_combination (a / 2) * hr

theorem sin_three_pi_div_four : Real.sin (3 * Real.pi / 4) = √2 / 2 := by
  rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]

/-- At angular distance `ε` from the massless point the axis eigenvalue, in units of `a`, is
`1 - cos ε + sin ε` — of first order in `ε`. -/
theorem axis_mass_near_boundary (ε : ℝ) :
    1 + √2 * Real.cos (3 * Real.pi / 4 - ε) = 1 - Real.cos ε + Real.sin ε := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [Real.cos_sub, cos_three_pi_div_four, sin_three_pi_div_four]
  linear_combination (-(Real.cos ε) / 2 + Real.sin ε / 2) * h2

end FHQM
