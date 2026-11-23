/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.Koide

/-!
# Koide relation as a circle-packing law (after J. Kocik, arXiv:1201.2067)

Oriented circles in the plane are unit space-like vectors of a Minkowski space `ℝ^{3,1}`; the
product of two of them is `circProd = (r₁² + r₂² - d²) / (2 r₁ r₂)` (`-1` for externally tangent
circles, `cos` of the angle between the radii at an intersection point otherwise), and curvature
is a linear functional given by a light-like vector (the point at infinity).

* `descartes_general`: four circles with all mutual products equal to `g`; their curvatures
  `b` then satisfy `(1 + 3g) Σ b² = g (Σ b)²` (algebraic core: `b = G c`, `cᵀ G c = 0`).
  `g = -1` is the classical Descartes circle theorem.
* `descartes_scale`: if the fourth circle is a line, the other three curvatures have
  `koideQ = g / (1 + 3g)`: `1/2` for tangent circles, `2/3` (Koide) for `g = -2/3`, `1` for
  `g = -1/2`.
* `kR`, `kD`, `koide_config_*`: an explicit symmetric figure — the unit circle and three circles
  of radius `6 + 3√5` centred `120°` apart — with all six mutual products equal to `-2/3`.
* `circPower_koide`, `koide_of_circles`: viewed from (inverted at) a point `P` of the unit
  circle at polar angle `φ`, the three curvatures are proportional to the powers of `P`, which
  equal `M (1 + √2 cos(θ + 2πk/3))` with `θ = φ + π`. So the Koide relation holds for every `P`,
  and the Koide angle `θ` *is the position of the point at infinity on the fourth circle*.

Nothing here fixes `g = -2/3` or the angle; this is a reformulation, not a mechanism.
-/

namespace FHQM
open Real

/-- Algebraic core of the generalized Descartes theorem. -/
theorem descartes_general (g c₁ c₂ c₃ c₄ : ℝ)
    (h : (1 - g) * (c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 + c₄ ^ 2) + g * (c₁ + c₂ + c₃ + c₄) ^ 2 = 0) :
    let s := c₁ + c₂ + c₃ + c₄
    let b : ℝ → ℝ := fun c => (1 - g) * c + g * s
    (1 + 3 * g) * (b c₁ ^ 2 + b c₂ ^ 2 + b c₃ ^ 2 + b c₄ ^ 2) =
      g * (b c₁ + b c₂ + b c₃ + b c₄) ^ 2 := by
  intro s b
  simp only [b, s]
  linear_combination (1 + 3 * g) * (1 - g) * h

/-- With the fourth circle a line (curvature `0`): the Koide-type ratio is `g / (1 + 3g)`. -/
theorem descartes_scale (g x y z : ℝ) (hg : 1 + 3 * g ≠ 0) (hs : x + y + z ≠ 0)
    (h : (1 + 3 * g) * (x ^ 2 + y ^ 2 + z ^ 2) = g * (x + y + z) ^ 2) :
    koideQ x y z = g / (1 + 3 * g) := by
  have h2 : (x + y + z) ^ 2 ≠ 0 := pow_ne_zero 2 hs
  rw [koideQ, div_eq_div_iff h2 hg]
  linear_combination h

theorem descartes_scale_values :
    (-1 : ℝ) / (1 + 3 * -1) = 1 / 2 ∧ (-2 / 3 : ℝ) / (1 + 3 * (-2 / 3)) = 2 / 3 ∧
      (-1 / 2 : ℝ) / (1 + 3 * (-1 / 2)) = 1 := by
  norm_num

/-- Minkowski product of two oriented circles with radii `r₁, r₂`, squared centre distance `d2`. -/
noncomputable def circProd (r₁ r₂ d2 : ℝ) : ℝ := (r₁ ^ 2 + r₂ ^ 2 - d2) / (2 * r₁ * r₂)

/-- Power of the point `(px, py)` with respect to the circle of centre `(cx, cy)`, radius `r`. -/
def circPower (px py cx cy r : ℝ) : ℝ := (px - cx) ^ 2 + (py - cy) ^ 2 - r ^ 2

/-- Radius of the three outer circles of the Koide figure. -/
noncomputable def kR : ℝ := 6 + 3 * √5
/-- Distance of their centres from the origin. -/
noncomputable def kD : ℝ := √2 * √5 * kR / 3

private theorem sq5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
private theorem sq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem kR_pos : 0 < kR := by unfold kR; positivity

theorem kD_two : 2 * kD = √2 * (2 + 4 * kR / 3) := by
  unfold kD kR; linear_combination 2 * √2 * sq5

theorem kD_sq : kD ^ 2 - kR ^ 2 + 1 = 2 + 4 * kR / 3 := by
  unfold kD kR
  linear_combination (√5 ^ 2 * (6 + 3 * √5) ^ 2 / 9) * sq2 + (2 * √5 ^ 2 + 8 * √5 + 9) * sq5

theorem kD_sq' : kD ^ 2 = 10 * kR ^ 2 / 9 := by
  unfold kD
  linear_combination (√5 ^ 2 * kR ^ 2 / 9) * sq2 + (2 * kR ^ 2 / 9) * sq5

/-- Squared distance between two of the outer centres. -/
theorem koide_config_dist (a b : ℝ) :
    (kD * cos a - kD * cos b) ^ 2 + (kD * sin a - kD * sin b) ^ 2 =
      kD ^ 2 * (2 - 2 * cos (a - b)) := by
  rw [cos_sub]
  linear_combination kD ^ 2 * sin_sq_add_cos_sq a + kD ^ 2 * sin_sq_add_cos_sq b

/-- Any two outer circles (centres `120°` apart, squared distance `3 kD²`) have product `-2/3`. -/
theorem koide_config_outer : circProd kR kR (3 * kD ^ 2) = -2 / 3 := by
  have h := kR_pos.ne'
  rw [circProd, kD_sq']
  field_simp
  ring

/-- Each outer circle and the unit circle have product `-2/3`. -/
theorem koide_config_inner : circProd 1 kR (kD ^ 2) = -2 / 3 := by
  have h := kR_pos.ne'
  rw [circProd, div_eq_iff (by positivity)]
  linear_combination -kD_sq

/-- The power of a point of the unit circle with respect to an outer circle is a Koide wave. -/
theorem circPower_koide (φ α : ℝ) :
    circPower (cos φ) (sin φ) (kD * cos α) (kD * sin α) kR =
      (2 + 4 * kR / 3) * (1 + √2 * cos (φ + π - α)) := by
  rw [show φ + π - α = (φ - α) + π by ring, cos_add_pi, cos_sub, circPower]
  linear_combination sin_sq_add_cos_sq φ + kD ^ 2 * sin_sq_add_cos_sq α + kD_sq -
    (cos φ * cos α + sin φ * sin α) * kD_two

/-- Seen from any point of the fourth circle, the three outer circles obey the Koide relation;
the Koide angle is the polar angle of that point (plus `π`). -/
theorem koide_of_circles (φ : ℝ) :
    koideQ (circPower (cos φ) (sin φ) (kD * cos 0) (kD * sin 0) kR)
      (circPower (cos φ) (sin φ) (kD * cos (-(2 * π / 3))) (kD * sin (-(2 * π / 3))) kR)
      (circPower (cos φ) (sin φ) (kD * cos (-(4 * π / 3))) (kD * sin (-(4 * π / 3))) kR) =
      2 / 3 := by
  have hM : (2 + 4 * kR / 3) ≠ 0 := by have := kR_pos; positivity
  rw [circPower_koide, circPower_koide, circPower_koide]
  have := brannen_koide (2 + 4 * kR / 3) (φ + π) hM
  convert this using 4 <;> ring_nf

end FHQM
