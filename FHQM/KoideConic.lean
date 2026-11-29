/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.KoideAlgebraic

/-!
# Brannen's formula as the equation of a conic: Koide's value is the rectangular hyperbola

The polar equation of a conic with a focus at the origin is `1/r = (1 + e cos ν)/p`. So Brannen's
`√m_k = a (1 + r cos(δ + 2πk/3))` says: `√m_k` are the reciprocal focal distances of three points
of a conic of eccentricity `e = r`, seen from the focus `120°` apart; by Kepler's second law the
masses `m_k ∝ 1/r_k²` are proportional to the angular velocities (and to the inverse-square
forces) at these points.

* `conic_ratio`: for any eccentricity `Q = (1 + e²/2)/3` — circle `1/3` (equal masses), parabola
  `1/2`, rectangular hyperbola `2/3`;
* `conic_koide_iff`: Koide's value iff `e² = 2`, the rectangular hyperbola;
* `conic_energy`: for a Kepler orbit `e² = 1 + E/E₁`, where `E₁` is the binding energy of the
  circular orbit with the same angular momentum, so `Q = 1/2 + E/(6E₁)`: Koide's value is
  `E = +E₁`;
* `rutherford_right_angle`: for `e = √2` the deflection angle `2 arcsin(1/e)` is a right angle —
  the incoming and the outgoing directions are perpendicular (the two states `A`, `B` of
  `FHQM.KoideExtremal`), and `band_zero` (`FHQM.KoideAiry`) is the point at infinity: the massless
  electron;
* `parabola_kissing`: for the parabola (`e = 1`) the square roots add up, `√u₁ + √u₃ = √u₂`: the
  rule for three circles touching each other and a line (Descartes' theorem with one curvature
  zero), in agreement with `Q = 1/2`.

**A pure number from a self-similar motion.**
* `stop_exponent`: `∫₀¹ x^α dx = 1/(1 + α)`. If the momentum falls as the power `α` of the remaining
  distance, the phase is `k₀ q₀/(1 + α)`: `2/3` for `α = 1/2` (a constant force), `1/2` for `α = 1`
  (a massless particle), `1` for `α = 0` (a sudden stop). The fraction is a scaling exponent; the
  product `k₀ q₀` is not fixed by it.

Nothing here fixes the angle `δ`: it is the direction of the three rays relative to the axis of
the conic.
-/

namespace FHQM

open Real

/-- Koide's ratio for the reciprocal focal distances `1 + e cos ν_k` of three points of a conic,
`120°` apart as seen from the focus: `(1 + e²/2)/3`, whatever the direction of the rays. -/
theorem conic_ratio (θ e : ℝ) :
    ((1 + e * Real.cos θ) ^ 2 + (1 + e * Real.cos (θ + 2 * π / 3)) ^ 2 +
        (1 + e * Real.cos (θ + 4 * π / 3)) ^ 2) /
      ((1 + e * Real.cos θ) + (1 + e * Real.cos (θ + 2 * π / 3)) +
        (1 + e * Real.cos (θ + 4 * π / 3))) ^ 2 = (1 + e ^ 2 / 2) / 3 := by
  have hs := design_sum θ
  have hq := design_sum_sq θ
  have hnum : (1 + e * Real.cos θ) ^ 2 + (1 + e * Real.cos (θ + 2 * π / 3)) ^ 2 +
      (1 + e * Real.cos (θ + 4 * π / 3)) ^ 2 = 3 + 3 / 2 * e ^ 2 := by
    linear_combination (2 * e) * hs + e ^ 2 * hq
  have hden : (1 + e * Real.cos θ) + (1 + e * Real.cos (θ + 2 * π / 3)) +
      (1 + e * Real.cos (θ + 4 * π / 3)) = 3 := by
    linear_combination e * hs
  rw [hnum, hden]
  ring

/-- Koide's value is exactly the rectangular hyperbola, `e² = 2`. -/
theorem conic_koide_iff (e : ℝ) : (1 + e ^ 2 / 2) / 3 = 2 / 3 ↔ e ^ 2 = 2 := by
  constructor <;> intro h <;> linarith

/-- For a Kepler orbit `e² = 1 + ε` with `ε = E/E₁` (energy in units of the binding energy of the
circular orbit with the same angular momentum): `Q = 1/2 + ε/6`. Circle `ε = −1`, parabola `ε = 0`,
Koide `ε = +1`. -/
theorem conic_energy (ε : ℝ) : (1 + (1 + ε) / 2) / 3 = 1 / 2 + ε / 6 := by ring

/-- `arcsin(1/√2) = π/4`: for `e = √2` the deflection angle `2 arcsin(1/e)` is a right angle. -/
theorem rutherford_right_angle : 2 * Real.arcsin (1 / √2) = π / 2 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : (0 : ℝ) < √2 := by positivity
  have hsin : Real.sin (π / 4) = 1 / √2 := by
    rw [Real.sin_pi_div_four, div_eq_div_iff (by norm_num) hs.ne']
    linear_combination h2
  have hmem : π / 4 ∈ Set.Icc (-(π / 2)) (π / 2) := by
    constructor <;> linarith [Real.pi_pos]
  rw [← hsin, Real.arcsin_eq_of_sin_eq rfl hmem]
  ring

/-- The parabola, `e = 1`: with half-angles `x, x + π/3, x + 2π/3` the square roots
`√(1 + cos 2x_k) ∝ cos x_k` satisfy `cos x + cos(x + 2π/3) = cos(x + π/3)` — the rule
`1/√r₂ = 1/√r₁ + 1/√r₃` for three circles touching each other and a line. -/
theorem parabola_kissing (x : ℝ) :
    Real.cos x + Real.cos (x + 2 * π / 3) = Real.cos (x + π / 3) := by
  rw [Real.cos_add, Real.cos_add, cos_two_pi_div_three, sin_two_pi_div_three, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  ring

/-- A pure number from a self-similar stop: `∫₀¹ x^α dx = 1/(1 + α)`. -/
theorem stop_exponent (α : ℝ) (hα : -1 < α) : ∫ x in (0 : ℝ)..1, x ^ α = 1 / (1 + α) := by
  have h : α + 1 ≠ 0 := by linarith
  rw [integral_rpow (Or.inl hα), Real.one_rpow, Real.zero_rpow h, sub_zero]
  congr 1
  ring

end FHQM
