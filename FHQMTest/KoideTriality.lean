import FHQM.KoideTriality
open FHQM Complex Matrix

/-! The three-fold rotation of the cube as a matrix, and what commutes with it. -/

example (x y z : ℂ) : cycP *ᵥ ![x, y, z] = ![y, z, x] := cycP_mulVec x y z

example : cycP * cycP * cycP = 1 := cycP_pow_three

example (M : Matrix (Fin 3) (Fin 3) ℂ) :
    M * cycP = cycP * M ↔ M = circ (M 0 0) (M 0 1) (M 0 2) := commute_cycP_iff M

/-- info: 'FHQM.commute_cycP_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms commute_cycP_iff

/-! Charges and spectrum. -/

example : omega ^ 3 = 1 := omega_cube
example : omega ^ 2 + omega + 1 = 0 := omega_sq_add

example (w : ℂ) (hw : w ^ 3 = 1) : cycP *ᵥ ![1, w, w ^ 2] = w • ![1, w, w ^ 2] :=
  cycP_eigen w hw

example (a b c w : ℂ) (hw : w ^ 3 = 1) :
    circ a b c *ᵥ ![1, w, w ^ 2] = (a + b * w + c * w ^ 2) • ![1, w, w ^ 2] :=
  circ_eigen a b c w hw

example (a s t : ℝ) :
    circ a (s + t * I) (s - t * I) *ᵥ ![1, 1, 1] = ((a + 2 * s : ℝ) : ℂ) • ![1, 1, 1] :=
  herm_circ_axis a s t

example (a s t : ℝ) :
    circ a (s + t * I) (s - t * I) *ᵥ ![1, omega, omega ^ 2] =
      ((a - s - √3 * t : ℝ) : ℂ) • ![1, omega, omega ^ 2] := herm_circ_omega a s t

example (a s t : ℝ) :
    circ a (s + t * I) (s - t * I) *ᵥ ![1, omega ^ 2, (omega ^ 2) ^ 2] =
      ((a - s + √3 * t : ℝ) : ℂ) • ![1, omega ^ 2, (omega ^ 2) ^ 2] := herm_circ_omega_sq a s t

/-- info: 'FHQM.herm_circ_omega' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms herm_circ_omega

example (x0 x1 x2 : ℝ) :
    ∃ a s t : ℝ, a + 2 * s = x0 ∧ a - s - √3 * t = x1 ∧ a - s + √3 * t = x2 :=
  herm_circ_any_spectrum x0 x1 x2

/-! The Koide condition for a circulant. -/

example (a s t : ℝ) (ha : a ≠ 0) :
    koideQ (a + 2 * s) (a - s - √3 * t) (a - s + √3 * t) = 2 / 3 ↔
      a ^ 2 = 2 * (s ^ 2 + t ^ 2) := circ_koide_iff a s t ha

/-- info: 'FHQM.circ_koide_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms circ_koide_iff

example (a b c : ℂ) :
    3 * (circ a b c * circ a b c).trace = 2 * (circ a b c).trace ^ 2 ↔ a ^ 2 = 2 * b * c :=
  circ_koide_trace a b c

example (a b c : ℂ) : (circ a b c).det = a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c := circ_det a b c

/-! The rotation that exchanges the two tetrahedra. -/

example (v : ℝ × ℝ × ℝ) : cubeR v = cubeS (cubeU v) := cubeR_eq v
example (v : ℝ × ℝ × ℝ) : parity3 (cubeR v) = -parity3 v := cubeR_parity v
example (v : ℝ × ℝ × ℝ) : cubeR (cubeT (cubeR v)) = cubeT (cubeT v) := cubeR_conj_cubeT v
example (a b c : ℂ) : matR * circ a b c * matR = circ a c b := matR_conj_circ a b c

example (a s t : ℝ) :
    matR * circ a (s + t * I) (s - t * I) * matR = circ a (s + t * I) (s - t * I) ↔ t = 0 :=
  herm_circ_reflect_iff a s t

/-- info: 'FHQM.herm_circ_reflect_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms herm_circ_reflect_iff

/-! The light state on the axis. -/

example (a s t : ℝ) (ha : 0 < a) (ht : 0 < t) (h0 : a + 2 * s = 0)
    (hK : a ^ 2 = 2 * (s ^ 2 + t ^ 2)) :
    a - s + √3 * t = (2 + √3) * (a - s - √3 * t) := koide_massless_ratio a s t ha ht h0 hK

example (ε : ℝ) :
    1 + √2 * Real.cos (3 * Real.pi / 4 - ε) = 1 - Real.cos ε + Real.sin ε :=
  axis_mass_near_boundary ε
