/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.KoideSquare

/-!
# A structural reading of `A ⊥ B`; the phase depends on how the particle is stopped

Two of the three assumptions of the shortest formulation (`FHQM.KoideExtremal`: the axes of the
states `A`, `B` are perpendicular; the cycle has unit size `Λ = 1`) are looked at once more. Nothing
here derives the angle `2/9`.

**A structural reading of `A ⊥ B`.** For a Dirac particle with a fixed spin the chirality `γ⁵` and
the rest energy `γ⁰` act as `σ_z` and `σ_x`: two anticommuting involutions.
* `anticommute_unbiased`: an eigenstate of one of two anticommuting symmetric operators has weight
  exactly `1/2` in the `+1` eigenspace of the other, in any dimension. If `A` is a chirality
  eigenstate and `B` the rest state, `|⟨A|B⟩|² = 1/2` is automatic — this is Koide's condition in
  the one-spin picture (`weak_koide_iff`).
* `dirac_plane_mass`, `dirac_plane_brannen`: a direction at the angle `θ` from the chirality axis is
  the state with `(p, μ)/E = (cos θ, sin θ)`; the product of its two weights is
  `(E + p + μ)²/(8E²)`, and `E + p + μ` is Brannen's `1 + √2 cos(θ − π/4)`.
* `equal_momentum_mass`: the bisector of `A` and `B` is `p = μ`, rapidity `arsinh 1`
  (`koide_distance`: the half-distance of the Lobachevsky plane of packet shapes).
This is an identification, not a derivation: why there are three directions, and their angle, is
not explained.

**How the particle is stopped.** The geometric phase of the cycle is the area swept by the centre
of the packet, so it depends on the path between the same two corner points:
* `sudden_stop_cycle`, `sudden_stop_geometric`: free flight and one kick back — the rectangle,
  phase `k₀ q₀`;
* `leg_cycle_geometric` (`FHQM.KoideExtremal`): a constant force — the parabola, `(2/3) k₀ q₀`;
* `cell_area_circle`: a spring, a quarter of the period — the circle, `(π/4) k₀ q₀`;
* `cell_area_chord`: a massless particle under a constant force — the chord, `(1/2) k₀ q₀`.
So `2/3` is the mark of a constant force acting all the way.

**Other homes of the same numbers** (no new assumption is removed by them):
* `chirp_max`, `chirp_max_iff`: `2D/(1 + D²) ≤ 1` with equality only at `D = 1` — the point of
  Koide's modulus is the point of the largest chirp of a spreading packet (the half-power point of
  a one-pole response);
* `barker_hasDerivAt`, `barker_latus_rectum`, `kepler_conic`: for a parabolic Kepler orbit with
  `D = tan(ν/2)` the radius is `(1 + D²)/2` and the time is `(D + D³/3)/2` (Barker's equation); at
  the latus rectum (`D = 1`) the time is `2/3`;
* `square_far_vertex`, `trine_sum_sq`, `trine_fourth_point`: the mass that minimizes Koide's ratio
  of four masses (arXiv:2605.09651) is, in the figure of `FHQM.KoideSquare`, the far vertex of the
  square.
-/

namespace FHQM

open Real Complex
open scoped InnerProductSpace

/-! ## Unbiasedness from anticommutation -/

/-- **Two anticommuting observables are unbiased.** Let `P` be symmetric, `P (R x) = −R (P x)` and
`P a = a` with `‖a‖ = 1`. Then `⟨a, R a⟩ = 0`, so the weight of `a` in the `+1` eigenspace of `R`
(projector `(1 + R)/2`) is exactly `1/2`. For a Dirac particle: `P = γ⁵`, `R = γ⁰`. -/
theorem anticommute_unbiased {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P R : E →ₗ[ℝ] E) (hP : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    (hanti : ∀ x, P (R x) = -R (P x)) (a : E) (ha : ‖a‖ = 1) (hPa : P a = a) :
    ⟪a, (1 / 2 : ℝ) • (a + R a)⟫_ℝ = 1 / 2 := by
  have h0 : ⟪a, R a⟫_ℝ = 0 := by
    have h1 : ⟪P a, R a⟫_ℝ = ⟪a, P (R a)⟫_ℝ := hP a (R a)
    rw [hanti, hPa, inner_neg_right] at h1
    linarith
  rw [inner_smul_right, inner_add_right, h0, real_inner_self_eq_norm_sq, ha]
  norm_num

/-- The two weights of the direction `θ`: `(1 + cos θ)/2` on the chirality axis and
`(1 + sin θ)/2` on the rest state. Their product is a square. -/
theorem dirac_plane_mass (θ : ℝ) :
    (1 + Real.cos θ) / 2 * ((1 + Real.sin θ) / 2) =
      (1 + Real.cos θ + Real.sin θ) ^ 2 / 8 := by
  have h := Real.sin_sq_add_cos_sq θ
  linear_combination (-1 / 8 : ℝ) * h

/-- … and its root is Brannen's formula: `E + p + μ = E (1 + √2 cos(θ − π/4))`. -/
theorem dirac_plane_brannen (θ : ℝ) :
    1 + Real.cos θ + Real.sin θ = 1 + √2 * Real.cos (θ - π / 4) := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  linear_combination (-(Real.cos θ + Real.sin θ) / 2) * h2

/-- The bisector of the two axes: `p = μ`. Then `μ/E = 1/√2` (angle `π/4`), and the rapidity has
`sinh η = p/μ = 1`. -/
theorem equal_momentum_mass (p μ E : ℝ) (hE : 0 < E) (hμ : 0 < μ) (h : p = μ)
    (hshell : E ^ 2 = p ^ 2 + μ ^ 2) : μ / E = Real.sin (π / 4) ∧ p / μ = 1 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : (0 : ℝ) < √2 := by positivity
  subst h
  have hE2 : E = √2 * p := by
    have : (E - √2 * p) * (E + √2 * p) = 0 := by linear_combination hshell - p ^ 2 * h2
    rcases mul_eq_zero.mp this with h1 | h1
    · linarith
    · have : 0 < E + √2 * p := by positivity
      linarith
  refine ⟨?_, div_self hμ.ne'⟩
  rw [Real.sin_pi_div_four, hE2, div_eq_div_iff (by positivity) (by norm_num)]
  linear_combination (-p) * h2

/-! ## How the particle is stopped -/

/-- **A sudden stop.** Boost by `k₀`, fly freely for the time `t`, kick back by `k₀`, translate back
by `2k₀t`, undo the spreading: the identity times `e^{-i k₀² t}`, on every state. -/
theorem sudden_stop_cycle (ψ : ℝ → ℂ) (k k₀ t : ℝ) :
    Complex.exp (I * (t * (k : ℂ) ^ 2)) *
        legShift (2 * k₀ * t)
          (legBoost (-k₀) (fun κ => Complex.exp (-(I * (t * (κ : ℂ) ^ 2))) * legBoost k₀ ψ κ)) k =
      Complex.exp (-(I * (t * (k₀ : ℂ) ^ 2))) * ψ k := by
  simp only [legShift, legBoost]
  have e : k - -k₀ - k₀ = k := by ring
  rw [e, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Its geometric phase for a centred state with `⟨k²⟩ = m₂`: total phase `−k₀²t` plus the
integrals of `⟨H⟩` (free flight `(m₂ + k₀²)t`, the kick back at the position `2k₀t`, the inverse
spreading `−m₂t`). It is `k₀·q₀` with `q₀ = 2k₀t`: the rectangle, not the area under a parabola. -/
theorem sudden_stop_geometric (k₀ t m2 : ℝ) :
    -(k₀ ^ 2 * t) + ((m2 + k₀ ^ 2) * t + k₀ * (2 * k₀ * t) - m2 * t) = k₀ * (2 * k₀ * t) := by
  ring

/-- The chord: a massless particle under a constant force. -/
theorem cell_area_chord : ∫ k in (0 : ℝ)..1, (1 - k) = 1 / 2 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun k : ℝ => k - k ^ 2 / 2) (1 - x) x := by
    intro x _
    have h := (hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).div_const 2)
    convert h using 1
    norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num

/-- The four areas in one line: chord `<` parabola `<` circle `<` rectangle. -/
theorem stop_paths_order : (1 / 2 : ℝ) < 2 / 3 ∧ (2 / 3 : ℝ) < π / 4 ∧ π / 4 < 1 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · have := Real.pi_gt_three
    have h := Real.pi_gt_d2
    linarith
  · have := Real.pi_lt_four
    linarith

/-! ## Other homes of the same numbers -/

/-- The chirp of a freely spreading packet, `2D/(1 + D²)`, never exceeds `1` … -/
theorem chirp_max (D : ℝ) : 2 * D / (1 + D ^ 2) ≤ 1 := by
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg (D - 1)]

/-- … and reaches it only at `D = 1`, the point of Koide's modulus `1/(1 + D²) = 1/2`. -/
theorem chirp_max_iff (D : ℝ) : 2 * D / (1 + D ^ 2) = 1 ↔ D = 1 := by
  have h : (1 + D ^ 2) ≠ 0 := by positivity
  rw [div_eq_one_iff_eq h]
  constructor
  · intro h1
    have h2 : (D - 1) ^ 2 = 0 := by linear_combination -h1
    have h3 : D - 1 = 0 := by simpa using h2
    linarith
  · rintro rfl
    norm_num

/-- Barker's equation for a parabolic Kepler orbit (semi-latus rectum `1`, unit angular momentum):
with `D = tan(ν/2)` the time from the perihelion is `(D + D³/3)/2`; its derivative is the radius
`(1 + D²)/2`. -/
theorem barker_hasDerivAt (D : ℝ) :
    HasDerivAt (fun x : ℝ => (x + x ^ 3 / 3) / 2) ((1 + D ^ 2) / 2) D := by
  have h := ((hasDerivAt_id' D).add ((hasDerivAt_pow 3 D).div_const 3)).div_const 2
  convert h using 1
  norm_num

/-- At the latus rectum (`D = 1`, true anomaly `π/2`) the time is `2/3`. -/
theorem barker_latus_rectum : ((1 : ℝ) + 1 ^ 3 / 3) / 2 = 2 / 3 := by norm_num

/-- The radius `(1 + D²)/2` and `cos ν = (1 − D²)/(1 + D²)` satisfy the equation of the parabola
`r (1 + cos ν) = 1`; `1/(2r)` is the squared modulus `1/(1 + D²)` of the spreading factor. -/
theorem kepler_conic (D : ℝ) : (1 + D ^ 2) / 2 * (1 + (1 - D ^ 2) / (1 + D ^ 2)) = 1 := by
  have h : (1 + D ^ 2) ≠ 0 := by positivity
  field_simp
  ring

/-- In the figure of `FHQM.KoideSquare`: the vertex of the square opposite to the reference side is
at the distance of a full side, `1 + √2 cos(π/4) = 2`. -/
theorem square_far_vertex : 1 + √2 * Real.cos (π / 4) = 2 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [Real.cos_pi_div_four]
  linear_combination (1 / 2 : ℝ) * h2

/-- For Koide's modulus the sum of the squares of the three Brannen roots is `6` (their sum is `3`). -/
theorem trine_sum_sq (θ : ℝ) :
    (1 + √2 * Real.cos θ) ^ 2 + (1 + √2 * Real.cos (θ + 2 * π / 3)) ^ 2 +
        (1 + √2 * Real.cos (θ + 4 * π / 3)) ^ 2 = 6 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs := design_sum θ
  have hq := design_sum_sq θ
  linear_combination (2 * √2) * hs + 2 * hq +
    (Real.cos θ ^ 2 + Real.cos (θ + 2 * π / 3) ^ 2 + Real.cos (θ + 4 * π / 3) ^ 2) * h2

/-- The root of the mass that minimizes Koide's ratio of four masses is `Σm/Σ√m` (arXiv:2605.09651).
For a Koide triple it is `6/3 = 2`: the far vertex of the square. -/
theorem trine_fourth_point (θ : ℝ) :
    ((1 + √2 * Real.cos θ) ^ 2 + (1 + √2 * Real.cos (θ + 2 * π / 3)) ^ 2 +
        (1 + √2 * Real.cos (θ + 4 * π / 3)) ^ 2) /
      ((1 + √2 * Real.cos θ) + (1 + √2 * Real.cos (θ + 2 * π / 3)) +
        (1 + √2 * Real.cos (θ + 4 * π / 3))) = 1 + √2 * Real.cos (π / 4) := by
  have hs := design_sum θ
  have hden : (1 + √2 * Real.cos θ) + (1 + √2 * Real.cos (θ + 2 * π / 3)) +
      (1 + √2 * Real.cos (θ + 4 * π / 3)) = 3 := by
    linear_combination √2 * hs
  rw [trine_sum_sq, hden, square_far_vertex]
  norm_num

end FHQM
