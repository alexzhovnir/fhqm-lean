/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.Basic

/-!
# The E₈ mass spectrum of the critical Ising chain (Zamolodchikov 1989)

A place in established physics where `E₈`, the golden ratio and a mass spectrum really meet.

**Physics (not formalized here).** The 2D Ising model at its critical temperature, perturbed by
a magnetic field, is an integrable field theory with a hidden `E₈` symmetry. It has eight
massive particles whose mass ratios are fixed numbers (A. B. Zamolodchikov, 1989):
`m₂ = 2 m₁ cos(π/5)`, `m₃ = 2 m₁ cos(π/30)`, `m₄ = 2 m₂ cos(7π/30)`, `m₅ = 2 m₂ cos(2π/15)`,
`m₆ = 2 m₂ cos(π/30)`, `m₇ = 4 m₂ cos(π/5) cos(7π/30)`, `m₈ = 4 m₂ cos(π/5) cos(2π/15)`.
The first ratio `m₂/m₁ = φ` was observed in the quasi-1D magnet CoNb₂O₆ (Coldea et al., Science
327 (2010) 177). It is a known fact of the theory that these masses form the Perron–Frobenius
eigenvector of the `E₈` Cartan matrix.

**What is proved here (pure algebra).**
* `e8Adj_eq_cartan`: the graph used is the `E₈` Dynkin diagram (`2 - A` is Mathlib's Cartan
  matrix `CartanMatrix.E 8` up to relabelling of nodes);
* `zam_eigen`: Zamolodchikov's masses satisfy `A m = 2cos(π/30) · m` (`30` is the Coxeter number
  of `E₈`); `zam_cartan_eigen` is the same for the Cartan matrix;
* `zam_pos`: all eight masses are positive;
* `e8_eigen_unique`: **every** eigenvector for this eigenvalue is a multiple of `zam` — the
  symmetry fixes all seven mass ratios, with no free parameter and no fitted integer;
* `zam_ratio_phi`: `m₂ / m₁ = φ`;
* `zam_golden_pairs`: the spectrum is four masses times `{1, φ}`.

Not proved in Lean: that `2cos(π/30)` is the largest eigenvalue (Perron–Frobenius; it follows
from positivity of the eigenvector by the general theorem), and the field theory itself.

Contrast with the FHQM mass law of this repository: there every particle carries two freely
chosen integers `(n, S)`, so agreement with data is not informative; here nothing is chosen.
-/

namespace FHQM

open Real

/-- Adjacency matrix of the E₈ Dynkin diagram, nodes labelled by particle number
(`Fin 8` index `i` is particle `i + 1`): edges `1—3—5—7—8—6—2` and `8—4`. -/
def e8AdjZ : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0;
     1, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1;
     0, 0, 1, 0, 0, 0, 1, 0;
     0, 1, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 1, 0, 0, 1;
     0, 0, 0, 1, 0, 1, 1, 0]

/-- The same matrix over `ℝ`. -/
noncomputable def e8Adj : Matrix (Fin 8) (Fin 8) ℝ := e8AdjZ.map (Int.cast : ℤ → ℝ)

/-- Particle number ↦ Bourbaki node of E₈ (0-based). -/
def e8Label : Fin 8 → Fin 8 := ![7, 0, 6, 1, 5, 2, 4, 3]

theorem e8Label_bijective : Function.Bijective e8Label := by decide

theorem e8Adj_eq_cartan : ∀ i j : Fin 8,
    (CartanMatrix.E 8 (e8Label i) (e8Label j) : ℤ) = (if i = j then 2 else 0) - e8AdjZ i j := by
  decide

theorem e8Adj_mulVec (v : Fin 8 → ℝ) :
    e8Adj.mulVec v =
      ![v 2, v 5, v 0 + v 4, v 7, v 2 + v 6, v 1 + v 7, v 4 + v 7, v 3 + v 5 + v 6] := by
  ext i
  fin_cases i <;>
    simp [e8Adj, e8AdjZ, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]

/-- Zamolodchikov's eight masses (in units of `m₁`). -/
noncomputable def zam : Fin 8 → ℝ :=
  ![1,
    2 * cos (π / 5),
    2 * cos (π / 30),
    4 * cos (π / 5) * cos (7 * π / 30),
    4 * cos (π / 5) * cos (2 * π / 15),
    4 * cos (π / 5) * cos (π / 30),
    8 * cos (π / 5) ^ 2 * cos (7 * π / 30),
    8 * cos (π / 5) ^ 2 * cos (2 * π / 15)]

theorem cos_pi_div_thirty :
    cos (π / 30) = cos (π / 5) * (√3 / 2) + sin (π / 5) * (1 / 2) := by
  rw [show π / 30 = π / 5 - π / 6 by ring, cos_sub, cos_pi_div_six, sin_pi_div_six]

theorem cos_two_pi_div_fifteen :
    cos (2 * π / 15) = 1 / 2 * cos (π / 5) + √3 / 2 * sin (π / 5) := by
  rw [show 2 * π / 15 = π / 3 - π / 5 by ring, cos_sub, cos_pi_div_three, sin_pi_div_three]

theorem cos_seven_pi_div_thirty :
    cos (7 * π / 30) =
      (2 * cos (π / 5) ^ 2 - 1) * (√3 / 2) + 2 * sin (π / 5) * cos (π / 5) * (1 / 2) := by
  rw [show 7 * π / 30 = 2 * (π / 5) - π / 6 by ring, cos_sub, cos_two_mul, sin_two_mul,
    cos_pi_div_six, sin_pi_div_six]

theorem cos_pi_div_five_rel : 4 * cos (π / 5) ^ 2 - 2 * cos (π / 5) - 1 = 0 := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [cos_pi_div_five]
  linear_combination (1 / 4 : ℝ) * h5

theorem sin_pi_div_five_rel : 4 * sin (π / 5) ^ 2 + 2 * cos (π / 5) - 3 = 0 := by
  linear_combination 4 * sin_sq_add_cos_sq (π / 5) - cos_pi_div_five_rel

set_option linter.unusedSimpArgs false in
/-- Zamolodchikov's masses are an eigenvector of the `E₈` graph with eigenvalue `2cos(π/30)`. -/
theorem zam_eigen : e8Adj.mulVec zam = (2 * cos (π / 30)) • zam := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2 := sin_pi_div_five_rel
  rw [cos_pi_div_five] at h2
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [e8Adj_mulVec]
  ext i
  fin_cases i <;> simp [zam]
  · ring
  · simp only [cos_pi_div_thirty, cos_two_pi_div_fifteen, cos_seven_pi_div_thirty, cos_pi_div_five]
    linear_combination (1/8 - √3^2/16) * h5 + (-1/4) * h2 + (-√5/8 - 3/8) * h3
  · simp only [cos_pi_div_thirty, cos_two_pi_div_fifteen, cos_seven_pi_div_thirty, cos_pi_div_five]
    linear_combination (-√3^2*√5^2/64 - √3^2*√5/16 - 3*√3^2/64 - √3*sin (π / 5)*√5/8 - √3*sin (π / 5)/8
      - sin (π / 5)^2/4 + √5/16 + 1/4) * h5 + (-√5/8 - 3/8) * h2 + (-√5/8 - 1/8) * h3
  · simp only [cos_pi_div_thirty, cos_two_pi_div_fifteen, cos_seven_pi_div_thirty, cos_pi_div_five]
    linear_combination (-√3^2*sin (π / 5)/8 + √3*√5^2/32 + 3*√3*√5/32 + √3/16 + sin (π / 5)*√5/8
      + sin (π / 5)/4) * h5 + (-√3*√5/8 - √3/8) * h2 + (-sin (π / 5)*√5/4 - 3*sin (π / 5)/4) * h3
  · simp only [cos_pi_div_thirty, cos_two_pi_div_fifteen, cos_seven_pi_div_thirty, cos_pi_div_five]
    linear_combination (-√3^2*√5/32 - 3*√3^2/32 + √5/16 + 1/4) * h5 + (-√5/8 - 1/8) * h2
      + (-√5/4 - 1/2) * h3
  · simp only [cos_pi_div_thirty, cos_two_pi_div_fifteen, cos_seven_pi_div_thirty, cos_pi_div_five]
    linear_combination (-√3^2*√5^3/128 - 5*√3^2*√5^2/128 - 7*√3^2*√5/128 - 11*√3^2/128
      - √3*sin (π / 5)*√5^2/16 - √3*sin (π / 5)*√5/4 - 3*√3*sin (π / 5)/16 - sin (π / 5)^2*√5/8 - 3*sin (π / 5)^2/8 + √5/16 + 7/16) * h5
      + (-√5/4 - 1/2) * h2 + (-√5/8 - 3/8) * h3
  · simp only [cos_pi_div_thirty, cos_two_pi_div_fifteen, cos_seven_pi_div_thirty, cos_pi_div_five]
    linear_combination (-√3^2*sin (π / 5)*√5/16 - 3*√3^2*sin (π / 5)/16 - √3*sin (π / 5)^2/4 + √3*√5^2/64 + √3*√5/8
      + 19*√3/64 + sin (π / 5)*√5/16 + 7*sin (π / 5)/16) * h5 + (-√3*√5/8 - 3*√3/8) * h2
      + (-sin (π / 5)*√5/2 - sin (π / 5)) * h3

/-- The same statement for the Cartan matrix `C = 2 - A`: eigenvalue `2 - 2cos(π/30)`. -/
theorem zam_cartan_eigen :
    (2 • (1 : Matrix (Fin 8) (Fin 8) ℝ) - e8Adj).mulVec zam = (2 - 2 * cos (π / 30)) • zam := by
  rw [Matrix.sub_mulVec, zam_eigen]
  ext i
  simp [sub_mul]

theorem cos_pos_small {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 4) : 0 < cos x :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

/-- All eight masses are positive. -/
theorem zam_pos : ∀ i, 0 < zam i := by
  have ha : 0 < cos (π / 5) := cos_pos_small (by positivity) (by linarith [pi_pos])
  have hb : 0 < cos (π / 30) := cos_pos_small (by positivity) (by linarith [pi_pos])
  have hc : 0 < cos (7 * π / 30) := cos_pos_small (by positivity) (by linarith [pi_pos])
  have hd : 0 < cos (2 * π / 15) := cos_pos_small (by positivity) (by linarith [pi_pos])
  intro i
  fin_cases i <;> simp [zam] <;> positivity

/-- No free parameters: every eigenvector of the `E₈` graph for the eigenvalue `2cos(π/30)` is a
multiple of Zamolodchikov's mass vector. -/
theorem e8_eigen_unique {v : Fin 8 → ℝ} (hv : e8Adj.mulVec v = (2 * cos (π / 30)) • v) :
    v = v 0 • zam := by
  have hl : (2 * cos (π / 30)) ≠ 0 :=
    (mul_pos two_pos (cos_pos_small (by positivity) (by linarith [pi_pos]))).ne'
  have z := zam_eigen
  rw [e8Adj_mulVec] at hv z
  have e0 : v 2 = 2 * cos (π / 30) * v 0 := by simpa using congrFun hv 0
  have e1 : v 5 = 2 * cos (π / 30) * v 1 := by simpa using congrFun hv 1
  have e2 : v 0 + v 4 = 2 * cos (π / 30) * v 2 := by simpa using congrFun hv 2
  have e3 : v 7 = 2 * cos (π / 30) * v 3 := by simpa using congrFun hv 3
  have e4 : v 2 + v 6 = 2 * cos (π / 30) * v 4 := by simpa using congrFun hv 4
  have e5 : v 1 + v 7 = 2 * cos (π / 30) * v 5 := by simpa using congrFun hv 5
  have e6 : v 4 + v 7 = 2 * cos (π / 30) * v 6 := by simpa using congrFun hv 6
  have e7 : v 3 + v 5 + v 6 = 2 * cos (π / 30) * v 7 := by simpa using congrFun hv 7
  have z0 : zam 2 = 2 * cos (π / 30) * zam 0 := by simpa using congrFun z 0
  have z2 : zam 0 + zam 4 = 2 * cos (π / 30) * zam 2 := by simpa using congrFun z 2
  have z3 : zam 7 = 2 * cos (π / 30) * zam 3 := by simpa using congrFun z 3
  have z4 : zam 2 + zam 6 = 2 * cos (π / 30) * zam 4 := by simpa using congrFun z 4
  have z5 : zam 1 + zam 7 = 2 * cos (π / 30) * zam 5 := by simpa using congrFun z 5
  have z6 : zam 4 + zam 7 = 2 * cos (π / 30) * zam 6 := by simpa using congrFun z 6
  have z7 : zam 3 + zam 5 + zam 6 = 2 * cos (π / 30) * zam 7 := by simpa using congrFun z 7
  have m0 : zam 0 = 1 := rfl
  have H2 : v 2 = v 0 * zam 2 := by
    linear_combination e0 - v 0 * z0 - (2 * cos (π / 30) * v 0) * m0
  have H4 : v 4 = v 0 * zam 4 := by
    linear_combination e2 - v 0 * z2 + (2 * cos (π / 30)) * H2 + v 0 * m0
  have H6 : v 6 = v 0 * zam 6 := by
    linear_combination e4 - v 0 * z4 + (2 * cos (π / 30)) * H4 - H2
  have H7 : v 7 = v 0 * zam 7 := by
    linear_combination e6 - v 0 * z6 + (2 * cos (π / 30)) * H6 - H4
  have H3 : v 3 = v 0 * zam 3 := by
    have : (2 * cos (π / 30)) * (v 3 - v 0 * zam 3) = 0 := by
      linear_combination -e3 + v 0 * z3 + H7
    have := (mul_eq_zero.1 this).resolve_left hl
    linarith
  have H5 : v 5 = v 0 * zam 5 := by
    linear_combination e7 - v 0 * z7 + (2 * cos (π / 30)) * H7 - H3 - H6
  have H1 : v 1 = v 0 * zam 1 := by
    linear_combination e5 - v 0 * z5 + (2 * cos (π / 30)) * H5 - H7
  funext i
  fin_cases i
  · show v 0 = v 0 * zam 0
    rw [m0, mul_one]
  · exact H1
  · exact H2
  · exact H3
  · exact H4
  · exact H5
  · exact H6
  · exact H7

/-- The golden ratio in the `E₈` spectrum: `m₂ / m₁ = φ`. -/
theorem zam_ratio_phi : zam 1 / zam 0 = phi := by
  show 2 * cos (π / 5) / 1 = phi
  rw [cos_pi_div_five]
  ring

theorem two_cos_pi_div_five : 2 * cos (π / 5) = phi := by
  rw [cos_pi_div_five]; ring

/-- Golden pairing: the eight `E₈` masses are four masses `m₁, m₃, m₄, m₅` together with their
`φ`-multiples `m₂ = φ m₁`, `m₆ = φ m₃`, `m₇ = φ m₄`, `m₈ = φ m₅`. In the literature this is attributed
to the folding of `E₈` onto the icosahedral (non-crystallographic) system `H₄`; that link is not
proved here. -/
theorem zam_golden_pairs :
    zam 1 = phi * zam 0 ∧ zam 5 = phi * zam 2 ∧ zam 6 = phi * zam 3 ∧ zam 7 = phi * zam 4 := by
  have h := two_cos_pi_div_five
  refine ⟨?_, ?_, ?_, ?_⟩
  · show 2 * cos (π / 5) = phi * 1
    rw [h, mul_one]
  · show 4 * cos (π / 5) * cos (π / 30) = phi * (2 * cos (π / 30))
    rw [← h]; ring
  · show 8 * cos (π / 5) ^ 2 * cos (7 * π / 30) = phi * (4 * cos (π / 5) * cos (7 * π / 30))
    rw [← h]; ring
  · show 8 * cos (π / 5) ^ 2 * cos (2 * π / 15) = phi * (4 * cos (π / 5) * cos (2 * π / 15))
    rw [← h]; ring

end FHQM
