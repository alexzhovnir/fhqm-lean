/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.FlavourPMNS
import FHQM.KoideHexagon

/-!
# Masses and mixing on one stage

In the basis where the charged leptons are diagonal, the vector `(√mₑ, √m_μ, √m_τ)` and the
neutrino mass states are vectors of the same three-dimensional space. Two exact statements tie
the two halves of the picture together.

**The tribimaximal basis is the Koide basis.** The tribimaximal neutrino states are
`ν₁ = (2,-1,-1)/√6`, `ν₂ = (1,1,1)/√3`, `ν₃ = (0,-1,1)/√2`. For a vector `(x, y, z)` let
`tbmW1`, `tbmW2`, `tbmW3` be the squares of its components along them.
* `tbmW_total`: they add up to `x² + y² + z²`;
* `koide_iff_tbm_weights`: the Koide relation holds iff `tbmW2 = tbmW1 + tbmW3` — the vector of
  square roots of the masses is shared equally between the state `ν₂` and the plane of `ν₁`, `ν₃`;
* `tbm_weights_circ`: for the spectrum `a + 2s`, `a - s ∓ √3 t` of `KoideTriality` the three
  weights are `6s²`, `3a²`, `6t²`: the part even under the exchange of the two tetrahedra lies
  along `ν₁`, the odd part along `ν₃`;
* `massless_equal_outer`: if in addition the first mass vanishes, the weights are `1/4, 1/2, 1/4`
  of the total.

**The mixing columns sit on the hexagon.** As triples of probabilities the three tribimaximal
columns are points of the plane of `KoideHexagon`:
* `tbm_columns_on_hexagon`: `(1/3,1/3,1/3)` is the centre; `(0,1/2,1/2)` is the midpoint of the
  side `x = 0`; `(2/3,1/6,1/6)` is the midpoint of the opposite side `x = 2(y+z)`; the half-turn
  exchanges the last two;
* `tbm_columns_equidistant`: the last two are at the same distance from the centre
  (`cosh² = 2`, i.e. `sinh = 1`);
* `tm1_iff_on_jump_side`: in the standard parametrization, `|U_e1|² = 2/3` iff the first column
  is fixed by the Vieta jump `jumpE` — it lies on the side of the second triangle;
* `theta13_zero_iff_on_wall`: `|U_e3|² = 0` iff the third column is fixed by the sign flip `flipE`
  — it lies on the side "mass = 0" of the first triangle.

**A number to be tested, not a result.** In the pattern with the first column fixed (TM1) the
other two states are the tribimaximal ones rotated by an angle `θ`, and `|U_e3|² = sin²θ / 3`
(`tm1_rotation`). The measured value corresponds to `θ = 14.87° ± 0.19°`.
`tm1_pi_div_twelve`: for `θ = π/12` the value is `(2 - √3)/12 ≈ 0.02233`. This value is the
prediction of a published `S₄` model (R. Krishnan, arXiv:1912.02451); `π/12` is also the angle at
which the electron would be massless on the Koide circle (`koide_massless_point`). Nothing here
derives `θ = π/12` or relates the two occurrences; see `the pre-registration log`.
-/

namespace FHQM

/-! ### The tribimaximal basis is the Koide basis -/

/-- Squared component along `ν₁ = (2,-1,-1)/√6`. -/
noncomputable def tbmW1 (x y z : ℝ) : ℝ := (2 * x - y - z) ^ 2 / 6

/-- Squared component along `ν₂ = (1,1,1)/√3`. -/
noncomputable def tbmW2 (x y z : ℝ) : ℝ := (x + y + z) ^ 2 / 3

/-- Squared component along `ν₃ = (0,-1,1)/√2`. -/
noncomputable def tbmW3 (_x y z : ℝ) : ℝ := (z - y) ^ 2 / 2

theorem tbmW_total (x y z : ℝ) :
    tbmW1 x y z + tbmW2 x y z + tbmW3 x y z = x ^ 2 + y ^ 2 + z ^ 2 := by
  unfold tbmW1 tbmW2 tbmW3; ring

/-- The three directions are the tribimaximal columns: unit length and mutually orthogonal. -/
theorem tbm_orthonormal :
    ((2 : ℝ) ^ 2 + (-1) ^ 2 + (-1) ^ 2) / 6 = 1 ∧ ((1 : ℝ) ^ 2 + 1 ^ 2 + 1 ^ 2) / 3 = 1 ∧
      ((0 : ℝ) ^ 2 + (-1) ^ 2 + 1 ^ 2) / 2 = 1 ∧ (2 : ℝ) * 1 + -1 * 1 + -1 * 1 = 0 ∧
      (2 : ℝ) * 0 + -1 * -1 + -1 * 1 = 0 ∧ (1 : ℝ) * 0 + 1 * -1 + 1 * 1 = 0 := by
  norm_num

/-- The Koide relation in the tribimaximal basis: the weight on `ν₂` equals the weight on the
plane of `ν₁` and `ν₃`. -/
theorem koide_iff_tbm_weights {x y z : ℝ} (h : x + y + z ≠ 0) :
    koideQ x y z = 2 / 3 ↔ tbmW2 x y z = tbmW1 x y z + tbmW3 x y z := by
  rw [koide_iff_equal_split h]
  unfold tbmW1 tbmW2 tbmW3
  constructor <;> intro h' <;> linarith

/-- For the spectrum of a Hermitian circulant the three weights are `6s²`, `3a²`, `6t²`. -/
theorem tbm_weights_circ (a s t : ℝ) :
    tbmW1 (a + 2 * s) (a - s - √3 * t) (a - s + √3 * t) = 6 * s ^ 2 ∧
      tbmW2 (a + 2 * s) (a - s - √3 * t) (a - s + √3 * t) = 3 * a ^ 2 ∧
      tbmW3 (a + 2 * s) (a - s - √3 * t) (a - s + √3 * t) = 6 * t ^ 2 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold tbmW1 tbmW2 tbmW3
  refine ⟨by ring, by ring, ?_⟩
  linear_combination (2 * t ^ 2) * h3

/-- If the first mass vanishes and the Koide relation holds, the weights on `ν₁`, `ν₂`, `ν₃` are
in the proportion `1 : 2 : 1`. -/
theorem massless_equal_outer (a s t : ℝ) (h0 : a + 2 * s = 0)
    (hK : a ^ 2 = 2 * (s ^ 2 + t ^ 2)) :
    tbmW1 (a + 2 * s) (a - s - √3 * t) (a - s + √3 * t) =
        tbmW3 (a + 2 * s) (a - s - √3 * t) (a - s + √3 * t) ∧
      tbmW2 (a + 2 * s) (a - s - √3 * t) (a - s + √3 * t) =
        2 * tbmW1 (a + 2 * s) (a - s - √3 * t) (a - s + √3 * t) := by
  obtain ⟨e1, e2, e3⟩ := tbm_weights_circ a s t
  have ht := koide_massless_axis a s t h0 hK
  have hs : s = -a / 2 := by linarith
  rw [e1, e2, e3]
  subst hs
  constructor <;> nlinarith

/-! ### The mixing columns on the hexagon -/

/-- The three tribimaximal columns, as points of the plane of the hexagon. -/
theorem tbm_columns_on_hexagon :
    swapC (1 / 3, 1 / 3, 1 / 3) = (1 / 3, 1 / 3, 1 / 3) ∧
    flipE (0, 1 / 2, 1 / 2) = (0, 1 / 2, 1 / 2) ∧
    jumpE (2 / 3, 1 / 6, 1 / 6) = (2 / 3, 1 / 6, 1 / 6) ∧
    swapC (0, 1 / 2, 1 / 2) = (2 / 3, 1 / 6, 1 / 6) ∧
    ((0 : ℝ) + 0) / 2 = 0 ∧ ((1 : ℝ) / 3 + 2 / 3) / 2 = 1 / 2 ∧
    ((2 : ℝ) / 3 + 2 / 3) / 2 = 2 / 3 ∧ ((0 : ℝ) + 1 / 3) / 2 = 1 / 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | (simp only [swapC, flipE, jumpE, Prod.mk.injEq]; norm_num)
      | norm_num

/-- The two columns on the sides are at the same distance from the centre: `cosh² = 2`. -/
theorem tbm_columns_equidistant :
    kB (1 / 3, 1 / 3, 1 / 3) (0, 1 / 2, 1 / 2) ^ 2 =
        2 * (kform (1 / 3, 1 / 3, 1 / 3) * kform (0, 1 / 2, 1 / 2)) ∧
      kB (1 / 3, 1 / 3, 1 / 3) (2 / 3, 1 / 6, 1 / 6) ^ 2 =
        2 * (kform (1 / 3, 1 / 3, 1 / 3) * kform (2 / 3, 1 / 6, 1 / 6)) := by
  simp only [kB, kform]
  norm_num

/-- The columns of `FlavourTBM`, computed from the axes of the cube, are these three points. -/
theorem tbm_columns_from_axes :
    (chargeWeight 1 (0, 1, 1), chargeWeight omega (0, 1, 1), chargeWeight (omega ^ 2) (0, 1, 1)) =
        ((2 / 3 : ℝ), (1 / 6 : ℝ), (1 / 6 : ℝ)) ∧
    (chargeWeight 1 (1, 0, 0), chargeWeight omega (1, 0, 0), chargeWeight (omega ^ 2) (1, 0, 0)) =
        ((1 / 3 : ℝ), (1 / 3 : ℝ), (1 / 3 : ℝ)) ∧
    (chargeWeight 1 (0, 1, -1), chargeWeight omega (0, 1, -1),
        chargeWeight (omega ^ 2) (0, 1, -1)) = ((0 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) := by
  obtain ⟨a1, a2, a3⟩ := tbm_column_one
  obtain ⟨b1, b2, b3⟩ := tbm_column_two
  obtain ⟨c1, c2, c3⟩ := tbm_column_three
  rw [a1, a2, a3, b1, b2, b3, c1, c2, c3]
  exact ⟨rfl, rfl, rfl⟩

/-- `|U_e1|² = 2/3` (pattern TM1) iff the first column lies on the side of the second triangle:
it is fixed by the Vieta jump. -/
theorem tm1_iff_on_jump_side (t12 t13 t23 δ : ℝ) :
    Complex.normSq (pmns t12 t13 t23 δ 0 0) = 2 / 3 ↔
      jumpE (Complex.normSq (pmns t12 t13 t23 δ 0 0), Complex.normSq (pmns t12 t13 t23 δ 1 0),
        Complex.normSq (pmns t12 t13 t23 δ 2 0)) =
      (Complex.normSq (pmns t12 t13 t23 δ 0 0), Complex.normSq (pmns t12 t13 t23 δ 1 0),
        Complex.normSq (pmns t12 t13 t23 δ 2 0)) := by
  have hn := pmns_col1_norm t12 t13 t23 δ
  rw [jumpE_fixed_iff]
  simp only
  constructor <;> intro h <;> linarith

/-- `|U_e3|² = 0` iff the third column lies on the side "mass = 0" of the first triangle. -/
theorem theta13_zero_iff_on_wall (t12 t13 t23 δ : ℝ) :
    Complex.normSq (pmns t12 t13 t23 δ 0 2) = 0 ↔
      flipE (Complex.normSq (pmns t12 t13 t23 δ 0 2), Complex.normSq (pmns t12 t13 t23 δ 1 2),
        Complex.normSq (pmns t12 t13 t23 δ 2 2)) =
      (Complex.normSq (pmns t12 t13 t23 δ 0 2), Complex.normSq (pmns t12 t13 t23 δ 1 2),
        Complex.normSq (pmns t12 t13 t23 δ 2 2)) := by
  rw [flipE_fixed_iff]

/-! ### The rotation angle of the pattern TM1 -/

/-- Rotating the tribimaximal states `ν₂`, `ν₃` by `θ` about `ν₁`: the rotated states stay
orthonormal, and the electron components squared are `cos²θ/3` and `sin²θ/3`. -/
theorem tm1_rotation (θ : ℝ) :
    (Real.cos θ * (1 / √3) + Real.sin θ * 0) ^ 2 = Real.cos θ ^ 2 / 3 ∧
      (-Real.sin θ * (1 / √3) + Real.cos θ * 0) ^ 2 = Real.sin θ ^ 2 / 3 ∧
      Real.cos θ ^ 2 / 3 + Real.sin θ ^ 2 / 3 + 2 / 3 = 1 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3' : (√3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hcs := Real.sin_sq_add_cos_sq θ
  refine ⟨?_, ?_, by linarith⟩
  · field_simp; linear_combination (-Real.cos θ ^ 2) * h3
  · field_simp; linear_combination (-Real.sin θ ^ 2) * h3

/-- The value of `|U_e3|²` if the rotation angle is exactly `π/12`: `(2 - √3)/12`. -/
theorem tm1_pi_div_twelve : Real.sin (Real.pi / 12) ^ 2 / 3 = (2 - √3) / 12 := by
  have h : Real.sin (Real.pi / 12) ^ 2 = 1 / 2 - Real.cos (2 * (Real.pi / 12)) / 2 :=
    Real.sin_sq_eq_half_sub _
  rw [h, show 2 * (Real.pi / 12) = Real.pi / 6 by ring, Real.cos_pi_div_six]
  ring

end FHQM
