/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.KoideTwist

/-!
# The lepton spectrum in one triangle of unit height

`FHQM.KoideSquare` reads Brannen's formula with three points and one line: the vertices of an
inscribed triangle and a side of the inscribed square. Here is the dual reading, one point and
three lines.

By Viviani's theorem the distances from a point inside an equilateral triangle to its three sides
add up to the height. Take the height `1` and let the distances be the shares
`p_k = √m_k / (√m_e + √m_μ + √m_τ)`. With the centre of the triangle as origin and polar
coordinates `(ρ, θ)` measured from the axis through a vertex, `p_k = 1/3 + ρ cos(θ + 2πk/3)`.

* `viviani_sum`: the shares add up to `1` for every point;
* `viviani_purity`: `Σ p_k² = 1/3 + (3/2) ρ²`;
* `viviani_koide_iff`: Koide's relation `Σ p_k² = 2/3` is `ρ = √2/3`;
* `koide_radius_geometric_mean`: `ρ² = (1/3)(2/3)` — the circle is the geometric mean of the
  inscribed circle (radius `1/3`) and the circumscribed circle (radius `2/3`);
* `koide_inner_square`, `koide_outer_square`: it is circumscribed about the square that is
  circumscribed about the inscribed circle (side `2/3`), and the square circumscribed about it is
  inscribed in the circumscribed circle;
* `koide_chord`: it cuts every side of the triangle in a chord of length `2/3`;
* `viviani_massless`: where it crosses a side, one share vanishes (a massless electron);
* `brannen_share`: with `ρ = √2/3` the share is Brannen's `(1 + √2 cos θ)/3`;
* `spiral_point`: the squared radius is `2/9`, the same number as Brannen's angle: in this figure
  the lepton point has `θ = ρ²` (Fermat's spiral; in the variable `ρ²`, Archimedes' spiral);
* `spiral_generations`: for the modulus `√(N − 1)` of the `N`-generation family the squared radius
  is `(N − 1)/N²` (`green_link_generations`): the coincidence `θ = ρ²` is the earlier one in a
  new form, not an independent fact;
* `resistor_triangle`: the resistance between two vertices of a triangle of three unit resistors
  is `2/3`;
* `lazy_walk`: the squared entries of `1 + bS + b̄S⁻¹` with `|b|² = 1/2`, normalised, are
  `1/2, 1/4, 1/4` — the lazy random walk on the triangle.

Nothing here derives the angle. The radian measure of an angle is an arc divided by a radius; an
angle equal to a ratio of two lengths of the figure is obtained by winding a segment on a circle,
which no algebraic construction does (`FHQM.KoideAlgebraic`).
-/

namespace FHQM

open Real

/-! ## One point and three sides -/

/-- **Viviani.** The three distances add up to the height, for every point. -/
theorem viviani_sum (ρ θ : ℝ) :
    (1 / 3 + ρ * Real.cos θ) + (1 / 3 + ρ * Real.cos (θ + 2 * π / 3)) +
      (1 / 3 + ρ * Real.cos (θ + 4 * π / 3)) = 1 := by
  linear_combination ρ * design_sum θ

/-- The sum of the squared shares depends on the distance from the centre only. -/
theorem viviani_purity (ρ θ : ℝ) :
    (1 / 3 + ρ * Real.cos θ) ^ 2 + (1 / 3 + ρ * Real.cos (θ + 2 * π / 3)) ^ 2 +
      (1 / 3 + ρ * Real.cos (θ + 4 * π / 3)) ^ 2 = 1 / 3 + 3 / 2 * ρ ^ 2 := by
  linear_combination (2 / 3 * ρ) * design_sum θ + ρ ^ 2 * design_sum_sq θ

/-- **Koide's relation is a circle in the triangle of shares**: `Σ p_k² = 2/3` iff the point is at
the distance `√2/3` from the centre. -/
theorem viviani_koide_iff (ρ θ : ℝ) (hρ : 0 ≤ ρ) :
    (1 / 3 + ρ * Real.cos θ) ^ 2 + (1 / 3 + ρ * Real.cos (θ + 2 * π / 3)) ^ 2 +
      (1 / 3 + ρ * Real.cos (θ + 4 * π / 3)) ^ 2 = 2 / 3 ↔ ρ = √2 / 3 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [viviani_purity]
  constructor
  · intro e
    have e2 : ρ ^ 2 = (√2 / 3) ^ 2 := by
      rw [div_pow, h2]
      linarith
    have hpos : (0 : ℝ) < √2 / 3 := by positivity
    have hmul : (ρ - √2 / 3) * (ρ + √2 / 3) = 0 := by linear_combination e2
    rcases mul_eq_zero.mp hmul with h | h
    · linarith
    · linarith
  · rintro rfl
    rw [div_pow, h2]
    norm_num

/-- The circle of Koide is the geometric mean of the inscribed circle (radius `1/3`) and the
circumscribed circle (radius `2/3`). -/
theorem koide_radius_geometric_mean : (√2 / 3 : ℝ) ^ 2 = 1 / 3 * (2 / 3) := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [div_pow, h2]
  norm_num

/-- The square inscribed in the circle of Koide has the side `2/3`: it is the square circumscribed
about the inscribed circle (side `2 · 1/3`). -/
theorem koide_inner_square : √2 * (√2 / 3) = 2 * (1 / 3 : ℝ) := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 3 : ℝ) * h2

/-- The square circumscribed about the circle of Koide (side `2ρ`) has the half-diagonal `2/3`:
it is inscribed in the circumscribed circle. -/
theorem koide_outer_square : √2 * (2 * (√2 / 3)) / 2 = (2 / 3 : ℝ) := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 3 : ℝ) * h2

/-- The circle of Koide cuts each side (at the distance `1/3` from the centre) in a chord of
half-length `1/3`: the chord is `2/3`. -/
theorem koide_chord : (√2 / 3 : ℝ) ^ 2 - (1 / 3) ^ 2 = (1 / 3) ^ 2 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [div_pow, h2]
  norm_num

/-- Where the circle crosses a side one share vanishes: the massless electron. -/
theorem viviani_massless : 1 / 3 + √2 / 3 * Real.cos (3 * π / 4) = 0 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [show 3 * π / 4 = π - π / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  linear_combination (-1 / 6 : ℝ) * h2

/-- On the circle the share is Brannen's expression. -/
theorem brannen_share (θ : ℝ) : 1 / 3 + √2 / 3 * Real.cos θ = (1 + √2 * Real.cos θ) / 3 := by
  ring

/-! ## The angle and the squared radius are one number -/

/-- The squared radius of the circle of Koide is `2/9` — the value of Brannen's angle. In the
triangle of unit height the lepton point has polar angle equal to its squared radius. -/
theorem spiral_point : (√2 / 3 : ℝ) ^ 2 = 2 / 9 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [div_pow, h2]
  norm_num

/-- For `N` generations with the modulus `√(N − 1)` the squared radius is `(N − 1)/N²`, the
one-step value of `green_link_generations`: the same coincidence in another form. -/
theorem spiral_generations (N : ℝ) (hN : 1 ≤ N) : (√(N - 1) / N) ^ 2 = (N - 1) / N ^ 2 := by
  rw [div_pow, Real.sq_sqrt (by linarith)]

/-! ## Two elementary pictures of the same numbers -/

/-- **Three equal resistors in a triangle.** Unit current enters at one vertex and leaves at the
next (Kirchhoff's equations with unit conductances); the potential difference is `2/3`. -/
theorem resistor_triangle (v₀ v₁ v₂ : ℝ) (h₀ : 2 * v₀ - v₁ - v₂ = 1)
    (h₁ : 2 * v₁ - v₀ - v₂ = -1) : v₀ - v₁ = 2 / 3 := by
  linarith

/-- **The lazy random walk on the triangle.** The squared moduli `1, 1/2, 1/2` of the entries of a
row of `1 + bS + b̄S⁻¹` with `|b|² = 1/2`, divided by their sum: stay with probability `1/2`, step
to either neighbour with `1/4`. -/
theorem lazy_walk :
    (1 : ℝ) / (1 + 1 / 2 + 1 / 2) = 1 / 2 ∧ (1 / 2 : ℝ) / (1 + 1 / 2 + 1 / 2) = 1 / 4 := by
  constructor <;> norm_num

end FHQM
