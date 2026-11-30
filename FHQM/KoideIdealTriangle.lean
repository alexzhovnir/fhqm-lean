/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.KoideStability

/-!
# Hyperbolic (Lobachevsky) geometry: the ideal triangle, its inscribed circle and horocycles

Along a horocycle the tangent direction turns by exactly the arc length, so in the hyperbolic plane
a length is an angle in radians with no `π`. This file records the exact numbers of one figure, the
ideal triangle with its inscribed circle, in the upper half-plane with vertices `−1`, `1`, `∞`:
the sides are the lines `x = ±1` and the unit semicircle; the inscribed circle is the Euclidean
circle with centre `(0, 2)` and radius `1`; the horocycles at `∞` are the lines `y = h`, and the
arc of `y = h` between the two sides has hyperbolic length `∫ dx / h = 2/h`.

* `incircle_tangent`: that circle touches all three sides;
* `incircle_radius`: its lowest and highest points are `y = 1` and `y = 3`, so `e^{2r} = 3` and
  `tanh r = 1/2`;
* `horocycle_arc`: the arc of `y = h` between the sides is `2/h`;
* `horocycle_arcs`: for `h = 1, 3, 9` (the far point of the circle, the near point, one diameter
  further) the arcs are `2`, `2/3`, `2/9`;
* `ideal_polygon_arc_iff`, `ideal_polygon_step_iff`: for the ideal `N`-gon, with `c = cos(π/N)`,
  the near arc is `2c/(1 + c)` and one diameter divides an arc by `(1 + c)/(1 − c)`; these equal
  `2/3` and `3` only for `c = 1/2`, i.e. `N = 3`;
* `wigner_triangle_angle`: the triangle with vertices at the Koide distance (`sinh C = 1`,
  `cosh C = √2`) from the centre has `cosh(side) = 5/2` and `cos(angle) = 5/7`.

* `schweikart_incircle`, `schweikart_arc`: in Schweikart's triangle (altitude `ln(1 + √2)`, the
  Koide distance) the horocycle through the foot of the altitude cuts an arc `1/√2`;
* `half_sine_arch`, `hypocycloid_arc`, `hypocycloid_generations`: one arc of the `N`-cusped
  hypocycloid is `(N − 1)/N²` of the cycloid arch, for every `N`.

* `lepton_line`, `lepton_line_unit`, `ideal_point_null`, `lepton_line_massless`: the three square
  roots of the masses are the products of the three ideal vertices with ONE line at the Koide
  distance; the angle is the direction of that line;
* `hexagon_inradius`, `hexagon_half_side`: the regular right-angled hexagon has the Koide distance
  as inradius and Koide's modulus in its half side;
* `cube_parallelism`: the law in the number of generations for the distance of the line.

* `entanglement_temperature`, `renyi_three`: Brannen's expression is the modular-Hamiltonian
  weight of an arc of three quarters of a circle; three replicas give `2/9`;
* `star_tetrahedron_volumes`: the volumes of the star tetrahedron in the cube.

Nothing here derives the angle: the coincidence holds for three generations only, and the Koide
distance `ln(1 + √2)` does not occur in this figure (`scripts/koide_bridges.py`, section FF).
-/

namespace FHQM

open Real

/-- The circle with centre `(0, 2)` and radius `1` touches the lines `x = ±1` (distance of the
centre from each is the radius) and the unit circle about the origin (distance of centres is the
sum of radii). -/
theorem incircle_tangent : |(0 : ℝ) - 1| = 1 ∧ |(0 : ℝ) + 1| = 1 ∧ √((0 : ℝ) ^ 2 + 2 ^ 2) = 1 + 1 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [show ((0 : ℝ) ^ 2 + 2 ^ 2) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- The hyperbolic diameter of that circle is `ln 3` (its points on the axis are `y = 1` and
`y = 3`), so `tanh r = 1/2`. -/
theorem incircle_radius : Real.tanh (Real.log 3 / 2) = 1 / 2 := by
  have h3 : Real.exp (Real.log 3 / 2) * Real.exp (Real.log 3 / 2) = 3 := by
    rw [← Real.exp_add, show Real.log 3 / 2 + Real.log 3 / 2 = Real.log 3 by ring,
      Real.exp_log (by norm_num)]
  have hpos : 0 < Real.exp (Real.log 3 / 2) := Real.exp_pos _
  have hinv : (Real.exp (Real.log 3 / 2))⁻¹ = Real.exp (Real.log 3 / 2) / 3 := by
    field_simp
    linarith
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, hinv]
  field_simp
  ring

/-- The arc of the horocycle `y = h` between the sides `x = −1` and `x = 1`. -/
theorem horocycle_arc (h : ℝ) : ∫ _ in (-1 : ℝ)..1, (1 / h) = 2 / h := by
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- The arcs through the far point of the inscribed circle, through its near point, and one
diameter further: `2`, `2/3`, `2/9`. -/
theorem horocycle_arcs :
    (∫ _ in (-1 : ℝ)..1, (1 / (1 : ℝ))) = 2 ∧ (∫ _ in (-1 : ℝ)..1, (1 / (3 : ℝ))) = 2 / 3 ∧
      (∫ _ in (-1 : ℝ)..1, (1 / (9 : ℝ))) = 2 / 9 := by
  exact ⟨by rw [horocycle_arc]; norm_num, horocycle_arc 3, horocycle_arc 9⟩

/-- In the ideal `N`-gon the near arc `2c/(1 + c)`, `c = cos(π/N)`, equals `2/3` only for
`c = 1/2`. -/
theorem ideal_polygon_arc_iff (c : ℝ) (hc : 0 ≤ c) : 2 * c / (1 + c) = 2 / 3 ↔ c = 1 / 2 := by
  have h1 : (1 + c) ≠ 0 := by positivity
  rw [div_eq_div_iff h1 (by norm_num)]
  constructor <;> intro h <;> linarith

/-- One diameter of the inscribed circle divides an arc by `(1 + c)/(1 − c)`; this is `3` only for
`c = 1/2`. -/
theorem ideal_polygon_step_iff (c : ℝ) (hc : c < 1) : (1 + c) / (1 - c) = 3 ↔ c = 1 / 2 := by
  have h1 : (1 - c) ≠ 0 := by linarith
  rw [div_eq_iff h1]
  constructor <;> intro h <;> linarith

/-- The triangle with vertices at the Koide distance from the centre, `120°` apart:
`cosh(side) = cosh² C − sinh² C · cos 120° = 5/2` for `cosh² C = 2`, `sinh² C = 1`, and the cosine
of its angle is `cosh a / (1 + cosh a) = 5/7`. -/
theorem wigner_triangle_angle :
    (2 : ℝ) - 1 * Real.cos (2 * π / 3) = 5 / 2 ∧ (5 / 2 : ℝ) / (1 + 5 / 2) = 5 / 7 := by
  refine ⟨?_, by norm_num⟩
  rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

/-! ## Schweikart's triangle and the rolling law (pass 31) -/

/-- Schweikart's triangle in the half-plane: sides `x = 0`, `x = 1` and the unit semicircle about
`(1, 0)`. The circle with centre `(1/2, √2)` and radius `1/2` touches the two lines and that
semicircle (distance of centres `3/2 = 1 + 1/2`). -/
theorem schweikart_incircle : √((1 / 2 - 1 : ℝ) ^ 2 + √2 ^ 2) = 1 + 1 / 2 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [h2, show ((1 / 2 - 1 : ℝ) ^ 2 + 2) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- The horocycle through the foot of the altitude (height `√2`) cuts between the sides `x = 0`
and `x = 1` an arc of length `1/√2` — Koide's modulus `|b|/a`. -/
theorem schweikart_arc : ∫ _ in (0 : ℝ)..1, (1 / √2) = 1 / √2 := by
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- One arch of `sin(t/2)`: the speed of a point of a rolling circle, integrated over one turn. -/
theorem half_sine_arch : ∫ t in (0 : ℝ)..(2 * π), Real.sin (t / 2) = 4 := by
  have h : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * π),
      HasDerivAt (fun t => -2 * Real.cos (t / 2)) (Real.sin (t / 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
    have h2 : HasDerivAt (fun t => -2 * Real.cos (t / 2)) (-2 * (-Real.sin (t / 2) * (1 / 2))) t :=
      ((Real.hasDerivAt_cos (t / 2)).comp t h1).const_mul (-2)
    have e : -2 * (-Real.sin (t / 2) * (1 / 2)) = Real.sin (t / 2) := by ring
    rw [e] at h2
    exact h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((Real.continuous_sin.comp (continuous_id.div_const 2)).intervalIntegrable _ _)]
  rw [show 2 * π / 2 = π by ring, Real.cos_pi, zero_div, Real.cos_zero]
  norm_num

/-- **The rolling law.** A circle of radius `x` rolls inside the unit circle; a point of it moves
with speed `2x(1 − x)|sin(t/2)|`, so one arc of the hypocycloid has length `8x(1 − x)`. For
`x = 1/N` this is `8(N − 1)/N²`: in units of the cycloid arch `8` it is the one-step angle of
`green_link_generations` for every `N`, and `2/9` for the deltoid. -/
theorem hypocycloid_arc (x : ℝ) :
    ∫ t in (0 : ℝ)..(2 * π), 2 * x * (1 - x) * Real.sin (t / 2) = 8 * (x * (1 - x)) := by
  rw [intervalIntegral.integral_const_mul, half_sine_arch]
  ring

/-- For `N` cusps (`x = 1/N`) the arc, in units of the cycloid arch, is `(N − 1)/N²`. -/
theorem hypocycloid_generations (N : ℝ) (hN : N ≠ 0) :
    8 * (1 / N * (1 - 1 / N)) / 8 = (N - 1) / N ^ 2 := by
  have h8 : 8 * (1 / N * (1 - 1 / N)) / 8 = 1 / N * (1 - 1 / N) := by ring
  rw [h8, eq_div_iff (pow_ne_zero 2 hN)]
  field_simp

/-! ## One line seen from three ideal points (pass 32) -/

/-- **The lepton spectrum is one line of Lobachevsky's plane.** In the hyperboloid model (product
`−tt' + xx' + yy'`) the ideal point in the direction `a` is `(1, cos a, sin a)` and the line at the
distance `p` from the centre, with perpendicular in the direction `φ`, has the unit normal
`(sinh p, cosh p cos φ, cosh p sin φ)`. For `sinh p = 1`, `cosh p = √2` their product is
`−(1 − √2 cos(a − φ))`: Brannen's expression. Koide's relation is the distance of the line; the
angle is its direction. -/
theorem lepton_line (a φ : ℝ) :
    -(1 : ℝ) * 1 + Real.cos a * (√2 * Real.cos φ) + Real.sin a * (√2 * Real.sin φ) =
      -1 + √2 * Real.cos (a - φ) := by
  rw [Real.cos_sub]
  ring

/-- That normal is a unit space-like vector: it is a line. -/
theorem lepton_line_unit (φ : ℝ) :
    -(1 : ℝ) ^ 2 + (√2 * Real.cos φ) ^ 2 + (√2 * Real.sin φ) ^ 2 = 1 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (Real.cos φ ^ 2 + Real.sin φ ^ 2) * h2 + 2 * Real.cos_sq_add_sin_sq φ

/-- The ideal point is a null vector. -/
theorem ideal_point_null (a : ℝ) : -(1 : ℝ) ^ 2 + Real.cos a ^ 2 + Real.sin a ^ 2 = 0 := by
  linear_combination Real.cos_sq_add_sin_sq a

/-- The line passes through an ideal vertex (a massless lepton) when the vertex is `45°` away from
the perpendicular: the angle of parallelism of the Koide distance. -/
theorem lepton_line_massless : -1 + √2 * Real.cos (π / 4) = 0 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [Real.cos_pi_div_four]
  linear_combination (1 / 2 : ℝ) * h2

/-- The regular right-angled hexagon: `cosh` of its inradius is `cos(π/4)/sin(π/6) = √2`, the
Koide distance. -/
theorem hexagon_inradius : Real.cos (π / 4) / Real.sin (π / 6) = √2 := by
  rw [Real.cos_pi_div_four, Real.sin_pi_div_six]
  ring

/-- Its half side has `cosh² = cos²(π/6)/sin²(π/4) = 3/2`, so `sinh² = 1/2`: Koide's modulus. -/
theorem hexagon_half_side : Real.cos (π / 6) ^ 2 = 3 / 2 * Real.sin (π / 4) ^ 2 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [Real.cos_pi_div_six, Real.sin_pi_div_four]
  linear_combination (1 / 4 : ℝ) * h3 - (3 / 8 : ℝ) * h2

/-- For `N` generations the line has `tanh p = 1/√(N − 1)`: the cosine of the angle between the
main diagonal and an edge of the `(N − 1)`-dimensional cube. -/
theorem cube_parallelism (N : ℝ) (hN : 1 < N) : (1 / √(N - 1)) ^ 2 = 1 / (N - 1) := by
  rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]

/-! ## Neutrinos on the same line; the electron as a gap (pass 33) -/

/-- **Neutrinos.** The same line (distance `C`), seen from the ideal points at `0`, `45°` and `180°`
from its perpendicular, gives `√2 − 1`, `0`, `−(√2 + 1)`: the masses of the silver texture
(Alikhanov's relation with a massless lightest state). The ends of the line are `90°` apart: it is
a side of the ideal square. -/
theorem neutrino_square_side :
    -1 + √2 * Real.cos 0 = √2 - 1 ∧ -1 + √2 * Real.cos (π / 4) = 0 ∧
      -1 + √2 * Real.cos π = -(√2 + 1) :=
  ⟨by rw [Real.cos_zero]; ring, lepton_line_massless, by rw [Real.cos_pi]; ring⟩

/-- **The electron is a gap.** If the vertex is `ε` beyond the end of the line, its product with
the line is `cos ε − sin ε − 1 = −ε − ε²/2 + …`: the square root of the lightest mass is the angle
by which the line misses the vertex. -/
theorem electron_gap (ε : ℝ) : -1 + √2 * Real.cos (π / 4 + ε) = Real.cos ε - Real.sin ε - 1 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
  linear_combination ((Real.cos ε - Real.sin ε) / 2) * h2

/-! ## Entanglement temperature; the star tetrahedron (passes 39, 40) -/

/-- **The mass formula as an entanglement temperature.** For an arc of half-width `θ₀` of a circle
the modular Hamiltonian of a 2d CFT vacuum has the local weight `(cos x − cos θ₀)/sin θ₀`
(Abt and Erdmenger, arXiv:1809.03516, eq. (4.14)). For `θ₀ = 3π/4` — an arc of three quarters of
the circle — it is Brannen's `1 + √2 cos x`. -/
theorem entanglement_temperature (x : ℝ) :
    (Real.cos x - Real.cos (π - π / 4)) / Real.sin (π - π / 4) = 1 + √2 * Real.cos x := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : (√2 / 2 : ℝ) ≠ 0 := by positivity
  rw [Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four, div_eq_iff hne]
  linear_combination (-(Real.cos x) / 2) * h2

/-- The coefficient of the logarithm in the third Rényi entropy of an arc, `c(n + 1)/(6n)` at
`n = 3`, `c = 1`, and the dimension of the three-replica twist field, `c(n² − 1)/(12n)`: both `2/9`. -/
theorem renyi_three : ((3 : ℝ) + 1) / (6 * 3) = 2 / 9 ∧ ((3 : ℝ) ^ 2 - 1) / (12 * 3) = 2 / 9 := by
  constructor <;> norm_num

/-- **The star tetrahedron in the cube.** With the volumes `1/3` (one tetrahedron), `1/6` (the
common octahedron) and `2/3` (the complement of a tetrahedron): inclusion–exclusion gives the star
`1/2`; `2/9` is a tetrahedron times its complement; and the Egyptian decomposition
`2/9 = 1/6 + 1/18` is the octahedron plus tetrahedron times octahedron. -/
theorem star_tetrahedron_volumes :
    (1 / 3 + 1 / 3 - 1 / 6 : ℝ) = 1 / 2 ∧ (1 / 3 : ℝ) * (1 - 1 / 3) = 2 / 9 ∧
      (1 / 6 : ℝ) + 1 / 3 * (1 / 6) = 2 / 9 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

end FHQM
