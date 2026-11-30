/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.KoideExtremal

/-!
# Triangle and square in one circle; `2/9` from a sum over harmonics

**The elementary picture.** Brannen's formula `√m_k = a (1 + √2 cos θ_k)`, `θ_k = δ + 2πk/3`, says:
inscribe an equilateral triangle and a square in one circle; the distances from the three
vertices of the triangle to (the line of) one side of the square are proportional to
`√m_τ, √m_e, √m_μ`.
* `triangle_square_distance`: the distance is `cos θ + cos(π/4)`;
* `polygon_side_ratio`, `square_side_koide`: for a side of a regular `n`-gon
  `Σd²/(Σd)² = (1 + 1/(2cos²(π/n)))/3`; it is Koide's `2/3` exactly for the square, for every
  rotation of the triangle;
* `common_vertex_massless`: a common vertex of the triangle and the square is a massless electron.

The angle `δ` is the rotation of the triangle from the symmetric position; for the leptons the
triangle is `π/12 − 2/9` (`2.27°`) short of sharing a vertex with the square. In the Klein model
this is the picture of `FHQM.KoideExtremal`: three ideal points and a geodesic seen from the centre
under a right angle (angle of parallelism `45°`).

**`2/9` from a compact harmonic sum.** In arXiv:2605.10245 (read: sections I, VI, IX–XI) the angle
is obtained as the response of the modes of an internal circle to one family step, with an
undetermined overall coefficient `λ_B`: `γ = λ_B Σ (1 − cos(2πn/3))/(πn)² = 2λ_B/9`. That paper
contains a construction close to the one-spin picture of `FHQM.KoideExtremal` (a two-component
seed, its symmetric square, the Koide cone, masses as squares) and the same numerical tests; it
predates this file and states that `λ_B = 1` is a unit-normalized benchmark, not a prediction.
* `bernoulli_two_eval`, `green_sum_parabola`, `green_sum_two_ninths`: the sum is the Bernoulli
  parabola `x(1 − x)`, equal to `2/9` at `x = 1/3`;
* `green_link_generations`: for `N` points it is `(N − 1)/N²`, the angle per hop of
  `FHQM.KoideGenerations`.

So the same number with the same undetermined unit coefficient arises in two ways: as the area
under a parabola (`leg_cycle_geometric`, coefficient `Λ`) and as a sum over harmonics
(coefficient `λ_B`). Neither determines the coefficient.
-/

namespace FHQM

open Real

/-! ## Triangle and square -/

/-- A point of the unit circle at angle `θ` is at the distance `cos θ + cos(π/4)` from the line of a
side of the inscribed square (the side seen from the centre in the direction `π`). Up to the factor
`√2` this is Brannen's `1 + √2 cos θ`. -/
theorem triangle_square_distance (θ : ℝ) :
    √2 * (Real.cos θ + Real.cos (π / 4)) = 1 + √2 * Real.cos θ := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [Real.cos_pi_div_four]
  linear_combination (1 / 2 : ℝ) * h2

/-- Distances from the vertices of an inscribed equilateral triangle to a chord at the distance `c`
from the centre: `Σd²/(Σd)² = (1 + 1/(2c²))/3`, whatever the rotation `θ` of the triangle. For a side
of a regular `n`-gon `c = cos(π/n)`. -/
theorem polygon_side_ratio (θ c : ℝ) (hc : c ≠ 0) :
    ((Real.cos θ + c) ^ 2 + (Real.cos (θ + 2 * π / 3) + c) ^ 2 +
        (Real.cos (θ + 4 * π / 3) + c) ^ 2) /
      ((Real.cos θ + c) + (Real.cos (θ + 2 * π / 3) + c) + (Real.cos (θ + 4 * π / 3) + c)) ^ 2 =
      (1 + 1 / (2 * c ^ 2)) / 3 := by
  have hs := design_sum θ
  have hq := design_sum_sq θ
  have hnum : (Real.cos θ + c) ^ 2 + (Real.cos (θ + 2 * π / 3) + c) ^ 2 +
      (Real.cos (θ + 4 * π / 3) + c) ^ 2 = 3 / 2 + 3 * c ^ 2 := by
    linear_combination hq + (2 * c) * hs
  have hden : (Real.cos θ + c) + (Real.cos (θ + 2 * π / 3) + c) + (Real.cos (θ + 4 * π / 3) + c) =
      3 * c := by
    linear_combination hs
  rw [hnum, hden]
  field_simp
  ring

/-- **Triangle and square.** For a side of the inscribed square the ratio is Koide's `2/3`, for
every rotation of the triangle. -/
theorem square_side_koide (θ : ℝ) :
    ((Real.cos θ + Real.cos (π / 4)) ^ 2 + (Real.cos (θ + 2 * π / 3) + Real.cos (π / 4)) ^ 2 +
        (Real.cos (θ + 4 * π / 3) + Real.cos (π / 4)) ^ 2) /
      ((Real.cos θ + Real.cos (π / 4)) + (Real.cos (θ + 2 * π / 3) + Real.cos (π / 4)) +
        (Real.cos (θ + 4 * π / 3) + Real.cos (π / 4))) ^ 2 = 2 / 3 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : Real.cos (π / 4) ≠ 0 := by
    rw [Real.cos_pi_div_four]; positivity
  rw [polygon_side_ratio θ _ hc, Real.cos_pi_div_four]
  have : (√2 / 2 : ℝ) ^ 2 = 1 / 2 := by linear_combination (1 / 4 : ℝ) * h2
  rw [this]
  norm_num

/-- When a vertex of the triangle coincides with a vertex of the square (angle `3π/4`) its distance
to the side vanishes: the massless electron. -/
theorem common_vertex_massless : Real.cos (3 * π / 4) + Real.cos (π / 4) = 0 := by
  rw [show 3 * π / 4 = π - π / 4 by ring, Real.cos_pi_sub]
  ring

/-- **The second square.** Brannen's neutrino angle is the charged one plus `π/12`. In the figure
this is the same triangle measured against a side of the dual square (the square rotated by `π/4`,
side normal at `π/4`): the signed distance from the vertex at angle `θ` to that side is
`cos(π/4) − cos(θ − π/4)`, and it equals the Brannen term of the next vertex shifted by `π/12`.
A vertex beyond the side gives the negative root. -/
theorem dual_square_distance (θ : ℝ) :
    Real.cos (θ + 2 * π / 3 + π / 12) + Real.cos (π / 4) =
      Real.cos (π / 4) - Real.cos (θ - π / 4) := by
  rw [show θ + 2 * π / 3 + π / 12 = θ - π / 4 + π by ring, Real.cos_add_pi]
  ring

/-- The two squares together are symmetric under a turn by `π/4`, the triangle under `2π/3`; the
figure repeats when the triangle is turned by `π/12` and mirrored: `2π/3 − 3·(π/4) = −π/12`. -/
theorem star_period : 2 * π / 3 - 3 * (π / 4) = -(π / 12) := by ring

/-! ## The harmonic sum -/

/-- The second Bernoulli polynomial: `B₂(x) = x² − x + 1/6`. -/
theorem bernoulli_two_eval (x : ℝ) :
    (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 2)).eval x = x ^ 2 - x + 1 / 6 := by
  simp [Polynomial.bernoulli_def, Finset.sum_range_succ, bernoulli_one, bernoulli_two,
    Polynomial.eval_monomial]
  ring

/-- **A rational number from a sum over harmonics.** The Green function of `−d²/dφ²` on a circle,
taken between two points a fraction `x` of the circle apart (minus its value at coinciding points),
is a parabola: `Σ_{n≥1} (1 − cos 2πnx)/(πn)² = x(1 − x)`. The `π²` of `ζ(2)` cancels. -/
theorem green_sum_parabola (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun n : ℕ => (1 - Real.cos (2 * π * n * x)) / (π ^ 2 * (n : ℝ) ^ 2)) (x * (1 - x)) := by
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have h1 := hasSum_zeta_two
  have h2 := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hx
  rw [bernoulli_two_eval] at h2
  have h3 := (h1.sub h2).div_const (π ^ 2)
  convert h3 using 1
  · funext n
    simp only [mul_one]
    ring
  · simp only [mul_one]
    norm_num [Nat.factorial]
    field_simp
    ring

/-- For one family step, a third of the circle: exactly `2/9` (the coefficient of
arXiv:2605.10245, eq. (43), whose overall factor `λ_B` is left undetermined there). -/
theorem green_sum_two_ninths :
    HasSum (fun n : ℕ => (1 - Real.cos (2 * π * n * (1 / 3))) / (π ^ 2 * (n : ℝ) ^ 2)) (2 / 9) := by
  have h := green_sum_parabola (1 / 3) ⟨by norm_num, by norm_num⟩
  convert h using 1
  norm_num

/-- For `N` equally spaced points the value per step is `(N − 1)/N²` — the same function of `N` as
the angle per hop of `FHQM.KoideGenerations`. -/
theorem green_link_generations (N : ℝ) (hN : N ≠ 0) : 1 / N * (1 - 1 / N) = (N - 1) / N ^ 2 := by
  field_simp

end FHQM
