import Mathlib

/-!
# Exact statements about the tree-level Compton amplitude

`docs/PREDICTIONS.md`, record 93; `docs/AMPLITUDE_RING_EN.md`, section 8.

1. **The amplitude from the Feynman rules, in Lean.**  Dirac matrices, unnormalised spinors,
   polarisation vectors and the two pole terms are defined here, and the link operator between the
   photon directions `0°` and `120°` at `s = 3m²` is computed from them: it equals
   `((1 + i)/2) [[3, −1], [1, 1]]`, a Jordan block (`link_matrix`, `link_jordan_feynman`).  This
   is the first statement of the project in which Lean certifies an amplitude itself rather than a
   formula about it.  `t` is a number with `t² = 3`; the physical case is `t = √3`.
2. **Defective spin–polarisation transfer** for every energy and angle, on the closed form of the
   link operator obtained by computer algebra (`scripts/compton_ring_symbolic.py`, checks 2.1–2.4):
   the discriminant identity, and a non-zero nilpotent traceless part along
   `(s − 1)² sin²(u/2) = 4s cos²(u/2)`, i.e. `ε tan(θ/2) = 1` (`link_discriminant`,
   `link_jordan`).  Here Lean checks the algebra; the closed forms are certified by computer
   algebra.
3. **The zero level of the tetrahedron**: the `Γ₈` block (closed form from
   `scripts/compton_groups_exact.py`, Q37b) is singular for every `r = √s`, with the levels
   `−4(s − 1)`, `0`, `4(s + 3)` times `1/(s + 2)` (`gamma8_det`, `gamma8_charpoly`).
-/

open Complex

namespace FHQM.ComptonExact

noncomputable section

set_option linter.unusedSimpArgs false


/-- Dirac matrices in the Dirac representation. -/
def gam0 : Matrix (Fin 4) (Fin 4) ℂ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]
def gam1 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0]
def gam2 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, -I; 0, 0, I, 0; 0, I, 0, 0; -I, 0, 0, 0]
def gam3 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 1, 0; 0, 0, 0, -1; -1, 0, 0, 0; 0, 1, 0, 0]

/-- `v̸ = v⁰γ⁰ − v¹γ¹ − v²γ² − v³γ³`. -/
def slash (v : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  v 0 • gam0 - v 1 • gam1 - v 2 • gam2 - v 3 • gam3

/-! Kinematics at `s = 3m²` (`m = 1`), photon directions `n₀ = (1, 0, 0)` and
`n₁ = (cos 120°, sin 120°, 0)`; `t` stands for `√3`.  Photon momentum `K = t/3`, electron energy
`E = 2t/3`. -/

/-- `P = p₁ + k₁` (direct channel) and `q = p₁ − k₂` (crossed channel). -/
def P (t : ℂ) : Fin 4 → ℂ := ![t, 0, 0, 0]
def Q (t : ℂ) : Fin 4 → ℂ := ![t / 3, -t / 6, -1 / 2, 0]

/-- Polarisation vectors: normal (`z`) and in-plane (`z × n`) for the incoming and outgoing
photon. -/
def eInN : Fin 4 → ℂ := ![0, 0, 0, 1]
def eInP : Fin 4 → ℂ := ![0, 0, 1, 0]
def eOutN : Fin 4 → ℂ := ![0, 0, 0, 1]
def eOutP (t : ℂ) : Fin 4 → ℂ := ![0, -t / 2, -1 / 2, 0]

/-- Unnormalised spinors `w = ((E + 1)χ, (σ·p)χ)` of the incoming electron `p₁ = (E, −K, 0, 0)`
and Dirac conjugates `w̄ = w†γ⁰` of the outgoing one `p₂ = (E, t/6, −1/2, 0)`; spin along `z`.
Both have the energy `E`, so the product of the two normalisations is `1/(E + 1) = 2t − 3`. -/
def wUp (t : ℂ) : Fin 4 → ℂ := ![2 * t / 3 + 1, 0, 0, -t / 3]
def wDown (t : ℂ) : Fin 4 → ℂ := ![0, 2 * t / 3 + 1, -t / 3, 0]
def wbUp (t : ℂ) : Fin 4 → ℂ := ![2 * t / 3 + 1, 0, 0, -(t / 6 + I / 2)]
def wbDown (t : ℂ) : Fin 4 → ℂ := ![0, 2 * t / 3 + 1, -(t / 6 - I / 2), 0]

/-- The tree-level amplitude `T = ū₂ [ε̸₂(P̸ + 1)ε̸₁/(s − 1) + ε̸₁(q̸ + 1)ε̸₂/(u − 1)] u₁` with
`s − 1 = 2` and `u − 1 = −1`. -/
def ampl (t : ℂ) (wb e2 w e1 : Fin 4 → ℂ) : ℂ :=
  (dotProduct wb (Matrix.mulVec (slash e2) (Matrix.mulVec (slash (P t) + 1) (Matrix.mulVec (slash e1) w))) / 2
    - dotProduct wb (Matrix.mulVec (slash e1) (Matrix.mulVec (slash (Q t) + 1) (Matrix.mulVec (slash e2) w))))
    * (2 * t - 3)

theorem link11 (t : ℂ) (ht : t ^ 2 = 3) :
    ((1 + Complex.I * t) / 2) * ampl t (wbUp t) (eOutN) (wUp t) (eInN) = 3 * (1 + Complex.I) / 2 := by
  simp [ampl, slash, P, Q, gam0, gam1, gam2, gam3, wbUp, wbDown, wUp, wDown, eOutN, eOutP, eInN, eInP,
    Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.add_apply, Matrix.one_apply]
  linear_combination (-Complex.I^3*t/6 - Complex.I^2*t^2/4 + Complex.I^2*t/8 - 13*Complex.I^2/24 + Complex.I*t^3/12 + 3*Complex.I*t^2/8 + Complex.I*t/12 + Complex.I/2 + t^2/12 + 3*t/8 + 1/3) * ht + (-Complex.I*t/8 + 3*t/8 - 5/4) * I_sq

theorem link12 (t : ℂ) (ht : t ^ 2 = 3) :
    ((1 + Complex.I * t) / 2) * ampl t (wbUp t) (eOutN) (wDown t) (eInP) = -(1 + Complex.I) / 2 := by
  simp [ampl, slash, P, Q, gam0, gam1, gam2, gam3, wbUp, wbDown, wUp, wDown, eOutN, eOutP, eInN, eInP,
    Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.add_apply, Matrix.one_apply]
  linear_combination (Complex.I^4*t/6 + Complex.I^3*t^2/4 + Complex.I^3*t/24 + 7*Complex.I^3/24 - 11*Complex.I^2*t^3/36 + Complex.I^2*t^2/8 + Complex.I^2*t + Complex.I^2/6 - 11*Complex.I*t^2/36 + Complex.I*t/8 + 3*Complex.I/4) * ht + (Complex.I^2*t/8 + Complex.I*t/8 + Complex.I/2 + 1/2) * I_sq

theorem link21 (t : ℂ) (ht : t ^ 2 = 3) :
    ((1 - Complex.I * t) / 2) * ampl t (wbDown t) (eOutP t) (wUp t) (eInN) = (1 + Complex.I) / 2 := by
  simp [ampl, slash, P, Q, gam0, gam1, gam2, gam3, wbUp, wbDown, wUp, wDown, eOutN, eOutP, eInN, eInP,
    Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.add_apply, Matrix.one_apply]
  linear_combination (Complex.I^4*t/12 + Complex.I^3*t^2/24 + Complex.I^3*t/48 - Complex.I^3/12 + Complex.I^2*t^3/12 - Complex.I^2*t^2/12 - 7*Complex.I^2*t/16 - 7*Complex.I^2/48 + 17*Complex.I*t^4/72 - 7*Complex.I*t^3/144 - 5*Complex.I*t^2/12 + Complex.I*t/16 + 25*Complex.I/48 - 17*t^3/72 + 7*t^2/144 + t/3 + 1/48) * ht + (Complex.I^2*t/16 + Complex.I*t/16 - Complex.I/16 - t/8 - 7/16) * I_sq

theorem link22 (t : ℂ) (ht : t ^ 2 = 3) :
    ((1 - Complex.I * t) / 2) * ampl t (wbDown t) (eOutP t) (wDown t) (eInP) = (1 + Complex.I) / 2 := by
  simp [ampl, slash, P, Q, gam0, gam1, gam2, gam3, wbUp, wbDown, wUp, wDown, eOutN, eOutP, eInN, eInP,
    Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.add_apply, Matrix.one_apply]
  linear_combination (-Complex.I^5*t/12 + Complex.I^4*t^2/8 + Complex.I^4*t/16 + Complex.I^4/12 + Complex.I^3*t^3/12 - Complex.I^3*t^2/6 - 11*Complex.I^3*t/48 - 3*Complex.I^3/16 - 17*Complex.I^2*t^4/72 + 7*Complex.I^2*t^3/144 + Complex.I^2*t^2/4 + 3*Complex.I^2*t/16 - Complex.I^2/48 + 17*Complex.I*t^3/72 - 7*Complex.I*t^2/144 - Complex.I*t/3 - Complex.I/48) * ht + (-Complex.I^3*t/16 + 3*Complex.I^2*t/16 + Complex.I^2/16 + Complex.I*t/8 - 9*Complex.I/16 - 1/2) * I_sq


/-- The link operator at `s = 3`, `u = 120°`, assembled from the amplitudes (turning basis:
the phases `e^{±iu/2} = (1 ± i t)/2`). -/
def linkFeynman (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((1 + I * t) / 2) * ampl t (wbUp t) eOutN (wUp t) eInN,
     ((1 + I * t) / 2) * ampl t (wbUp t) eOutN (wDown t) eInP;
     ((1 - I * t) / 2) * ampl t (wbDown t) (eOutP t) (wUp t) eInN,
     ((1 - I * t) / 2) * ampl t (wbDown t) (eOutP t) (wDown t) eInP]

theorem link_matrix (t : ℂ) (ht : t ^ 2 = 3) :
    linkFeynman t = ((1 + I) / 2) • !![(3 : ℂ), -1; 1, 1] := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [linkFeynman, link11 t ht, link12 t ht, link21 t ht, link22 t ht] <;> ring

/-- Consequence: the link operator built from the Feynman rules is a Jordan block with the
eigenvalue `1 + i` — `(A − (1 + i))² = 0` and `A ≠ (1 + i)·1`. -/
theorem link_jordan_feynman (t : ℂ) (ht : t ^ 2 = 3) :
    (linkFeynman t - (1 + I) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ^ 2 = 0 ∧
      linkFeynman t - (1 + I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 := by
  rw [link_matrix t ht]
  constructor
  · ext i k
    fin_cases i <;> fin_cases k <;>
      simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring_nf
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp at h01
    have h2 := congrArg Complex.re h01
    simp at h2


/-- Numerators of the link operator in block 1 (multiplied by `r D`), `r = √s`, `c = cos(u/2)`,
`q = sin(u/2)`, `D = s c² + q²`. -/
def a11 (r c q : ℂ) : ℂ := (r * c + I * q) * ((r ^ 2 * c ^ 2 + q ^ 2) + r ^ 2)
def a22 (r c q : ℂ) : ℂ :=
  (r ^ 2 - 1) * q ^ 2 * (r * c + I * q) + 2 * (r ^ 2 * c ^ 2 - q ^ 2) * (r * c - I * q)
def a21 (r c q : ℂ) : ℂ := I * (r ^ 2 - 1) * q ^ 2 * (r * c - I * q)

theorem link_discriminant (r c q : ℂ) (h : c ^ 2 + q ^ 2 = 1) :
    (a11 r c q - a22 r c q) ^ 2 - 4 * a21 r c q ^ 2
      = 4 * q ^ 2 * ((r ^ 2 - 1) ^ 2 * q ^ 2 - 4 * r ^ 2 * c ^ 2) * (r * c - I * q) ^ 2 := by
  unfold a11 a22 a21
  linear_combination (c^4*r^6 - 6*c^3*Complex.I*q*r^5 + 9*c^2*Complex.I^2*q^2*r^4 + c^2*q^2*r^6 + 8*c^2*q^2*r^4 - c^2*r^6 + 2*c*Complex.I*q^3*r^5 - 8*c*Complex.I*q^3*r^3 - 2*c*Complex.I*q*r^5 - 4*Complex.I^2*q^4*r^6 - 7*Complex.I^2*q^4*r^4 + 12*Complex.I^2*q^4*r^2 + 15*Complex.I^2*q^2*r^4 - 4*q^4*r^6 - 8*q^4*r^4 + 12*q^4*r^2 + 16*q^2*r^4) * h + (8*c*Complex.I*q^5*r^5 - 16*c*Complex.I*q^5*r^3 + 8*c*Complex.I*q^5*r - 4*Complex.I^2*q^6*r^4 + 8*Complex.I^2*q^6*r^2 - 4*Complex.I^2*q^6 + 4*q^6*r^6 + 8*q^6*r^4 - 12*q^6*r^2 - 4*q^4*r^6 - 24*q^4*r^4 + 12*q^4*r^2 + 16*q^2*r^4) * I_sq

/-- The traceless part of the link operator. -/
def N (r c q : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(a11 r c q - a22 r c q) / 2, -a21 r c q; a21 r c q, -(a11 r c q - a22 r c q) / 2]

theorem N_sq (r c q : ℂ) :
    N r c q * N r c q
      = (((a11 r c q - a22 r c q) ^ 2 - 4 * a21 r c q ^ 2) / 4) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [N, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- On the curve `(s - 1)² q² = 4 s c²` (that is `ε tan(θ/2) = 1`), with real parameters,
`s ≠ 1` and `q ≠ 0`, the traceless part of the link operator is a non-zero nilpotent matrix:
the link operator is a Jordan block with a single eigenvector. -/
theorem link_jordan (r c q : ℝ) (h : c ^ 2 + q ^ 2 = 1)
    (hcurve : (r ^ 2 - 1) ^ 2 * q ^ 2 = 4 * r ^ 2 * c ^ 2) (hr : r ^ 2 ≠ 1) (hq : q ≠ 0) :
    N r c q * N r c q = 0 ∧ N r c q ≠ 0 := by
  have hC : ((c : ℂ)) ^ 2 + (q : ℂ) ^ 2 = 1 := by exact_mod_cast h
  have hcurveC : (((r : ℂ)) ^ 2 - 1) ^ 2 * (q : ℂ) ^ 2 - 4 * (r : ℂ) ^ 2 * (c : ℂ) ^ 2 = 0 := by
    have := congrArg (fun x : ℝ => (x : ℂ)) hcurve
    push_cast at this
    linear_combination this
  constructor
  · rw [N_sq, link_discriminant _ _ _ hC]
    have : (4 : ℂ) * (q : ℂ) ^ 2 * ((((r : ℂ)) ^ 2 - 1) ^ 2 * (q : ℂ) ^ 2 - 4 * (r : ℂ) ^ 2 * (c : ℂ) ^ 2)
        * ((r : ℂ) * c - I * q) ^ 2 = 0 := by rw [hcurveC]; ring
    rw [this]; simp
  · intro hN
    have h10 := congrFun (congrFun hN 1) 0
    simp [N] at h10
    unfold a21 at h10
    have hr' : ((r : ℂ)) ^ 2 - 1 ≠ 0 := by
      intro h0
      apply hr
      have : ((r ^ 2 - 1 : ℝ) : ℂ) = 0 := by push_cast; exact h0
      have := Complex.ofReal_eq_zero.mp this
      linarith
    have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
    have hl : (r : ℂ) * c - I * q ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      simp at this
      exact hq this
    rcases mul_eq_zero.mp h10 with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · rcases mul_eq_zero.mp h2 with h3 | h3
        · exact I_ne_zero h3
        · exact hr' h3
      · exact hq' (pow_eq_zero_iff (by norm_num) |>.mp h2)
    · exact hl h1



/-- The `Γ₈` block of the tetrahedron times `s + 2`, `r = √s`, in the basis (kernel copy,
`k̂ × ε` copy, `ε` copy); `t` stands for `√2`. -/
def gamma8 (r t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-2 * (r - 1) * (r + 3), t * (r - 1) ^ 2, t * (r - 1) * (r + 3);
     t * (r - 1) ^ 2, (r - 1) ^ 2, -(r - 1) * (3 * r + 1);
     t * (r - 1) * (r + 3), -(r - 1) * (3 * r + 1), (r + 3) ^ 2]

theorem gamma8_det (r t : ℝ) (ht : t ^ 2 = 2) : (gamma8 r t).det = 0 := by
  rw [Matrix.det_fin_three]
  simp [gamma8]
  linear_combination (-(24 - 64 * r + 24 * r ^ 2 + 64 * r ^ 3 - 56 * r ^ 4 + 8 * r ^ 6)) * ht

theorem gamma8_trace (r t : ℝ) : (gamma8 r t).trace = 16 := by
  simp [gamma8, Matrix.trace, Fin.sum_univ_three]; ring

/-- The characteristic polynomial: the three levels (times `s + 2`) are `−4(s − 1)`, `0`,
`4(s + 3)` with `s = r²`. -/
theorem gamma8_charpoly (r t x : ℝ) (ht : t ^ 2 = 2) :
    (gamma8 r t - x • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det
      = -x * (x + 4 * (r ^ 2 - 1)) * (x - 4 * (r ^ 2 + 3)) := by
  rw [Matrix.det_fin_three]
  simp [gamma8]
  linear_combination (-8*r^6 + 2*r^4*x + 56*r^4 - 64*r^3 + 4*r^2*x - 24*r^2 - 16*r*x + 64*r + 10*x - 24) * ht

/-! ### The line of exceptional points: tangency form and the singular-value ratio (record 98) -/

/-- On the unit circle `c² + q² = 1` (`c = cos(u/2)`, `q = sin(u/2)`, `r = √s`) the condition of
`link_jordan` is equivalent to `(r² + 1)² q² = 4 r²`, i.e. `E · sin(u/2) = 1` with
`E = (r² + 1)/(2r) = cosh y`: in velocity space the geodesic joining the two photon directions is
tangent to the circle of radius `y` on which the electron velocities lie. -/
theorem ep_line_tangency (r c q : ℝ) (h : c ^ 2 + q ^ 2 = 1) :
    (r ^ 2 - 1) ^ 2 * q ^ 2 = 4 * r ^ 2 * c ^ 2 ↔ (r ^ 2 + 1) ^ 2 * q ^ 2 = 4 * r ^ 2 := by
  constructor
  · intro hh; linear_combination hh + 4 * r ^ 2 * h
  · intro hh; linear_combination hh - 4 * r ^ 2 * h

/-- `ρ + 1/ρ` for the two singular values of the link operator along the line of exceptional
points, as a function of the photon energy `ε = ω/m` (closed form derived by computer algebra in
`scripts/ep_continuations.py`; only its algebraic properties are proved here). -/
def epRatio (e : ℝ) : ℝ := 2 + 4 * e ^ 2 * (e ^ 2 + 1) / ((e + 1) ^ 2 * (e ^ 4 + 1))

theorem epRatio_symm (e : ℝ) (he : 0 < e) : epRatio (1 / e) = epRatio e := by
  unfold epRatio
  have h1 : (e + 1) ^ 2 * (e ^ 4 + 1) ≠ 0 := by positivity
  have h2 : (1 / e + 1) ^ 2 * ((1 / e) ^ 4 + 1) ≠ 0 := by positivity
  field_simp
  ring

theorem epRatio_one : epRatio 1 = 3 := by norm_num [epRatio]

theorem epRatio_le_three (e : ℝ) (he : 0 < e) : epRatio e ≤ 3 := by
  unfold epRatio
  have hD : 0 < (e + 1) ^ 2 * (e ^ 4 + 1) := by positivity
  rw [← sub_nonneg]
  have key : (3 : ℝ) - (2 + 4 * e ^ 2 * (e ^ 2 + 1) / ((e + 1) ^ 2 * (e ^ 4 + 1)))
      = (e - 1) ^ 2 * (e ^ 4 + 4 * e ^ 3 + 4 * e ^ 2 + 4 * e + 1) / ((e + 1) ^ 2 * (e ^ 4 + 1)) := by
    field_simp
    ring
  rw [key]
  positivity

/-- The value `3` at `ε = 1` is `φ² + φ⁻²` for the golden ratio `φ = (1 + √5)/2`. -/
theorem golden_sq_add_inv (φ : ℝ) (hφ : φ = (1 + Real.sqrt 5) / 2) :
    φ ^ 2 + 1 / φ ^ 2 = 3 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < φ := by rw [hφ]; positivity
  have hφ2 : φ ^ 2 = φ + 1 := by rw [hφ]; linear_combination h5 / 4
  field_simp
  nlinarith [hφ2]


/-! ### The Compton map in the Jacob–Wick helicity basis at 511 keV / 90° (record 100)

In the helicity basis `RR, RL, LR, LL` of Blasone et al. (arXiv:2604.10136), with the photon as
particle `a` and the electron as particle `b`, the tree-level Compton map at `s = 3`, `u = 120°`
is `M = ½ · jwTwice` (computed numerically in `scripts/ep_jacob_wick.py`; only its algebra is
proved here). With `q(x) = x² − 2x + 2 = (x − (1 + i))(x − (1 − i))`, irreducible over `ℚ`:
`q(M) ≠ 0` and `q(M)² = 0`, so the minimal polynomial of `M` is `q²` (degree 4). Over `ℂ` each of
`1 ± i` therefore carries one Jordan block of size 2: two exceptional points at once. -/

def jwTwice : Matrix (Fin 4) (Fin 4) ℤ :=
  !![3, -1, 1, -1; 1, 1, 3, 1; 1, -3, 1, -1; 1, 1, 1, 3]

/-- `4 q(M) = (2M)² − 4(2M) + 8`. -/
def jwN : Matrix (Fin 4) (Fin 4) ℤ :=
  jwTwice * jwTwice - (4 : ℤ) • jwTwice + Matrix.diagonal (fun _ => (8 : ℤ))

theorem jwN_eq : jwN = !![4, -4, -4, -4; 4, -4, -4, -4; -4, 4, -4, -4; 4, -4, 4, 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jwN, jwTwice, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal_apply]

theorem jwN_sq : jwN * jwN = 0 := by
  rw [jwN_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

theorem jwN_ne : jwN ≠ 0 := by
  rw [jwN_eq]; intro h; have := congrFun (congrFun h 0) 0; simp at this

/-- The map itself, over `ℂ`. -/
def jwMap : Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℂ) • jwTwice.map (Int.cast)

/-- `(M − (1 + i))(M − (1 − i)) = q(M) = ¼ jwN`. -/
theorem jwMap_factor :
    (jwMap - (1 + I) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) *
        (jwMap - (1 - I) • (1 : Matrix (Fin 4) (Fin 4) ℂ))
      = (1 / 4 : ℂ) • jwN.map (Int.cast) := by
  rw [jwN_eq]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jwMap, jwTwice, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, Matrix.sub_apply] <;>
    ring_nf <;> simp <;> ring


end

end FHQM.ComptonExact
