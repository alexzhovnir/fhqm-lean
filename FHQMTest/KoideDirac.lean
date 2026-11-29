import FHQM.KoideDirac
open FHQM Real Complex
open scoped InnerProductSpace

/-! A structural reading of `A ⊥ B`; the phase depends on how the particle is stopped. -/

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P R : E →ₗ[ℝ] E) (hP : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    (hanti : ∀ x, P (R x) = -R (P x)) (a : E) (ha : ‖a‖ = 1) (hPa : P a = a) :
    ⟪a, (1 / 2 : ℝ) • (a + R a)⟫_ℝ = 1 / 2 := anticommute_unbiased P R hP hanti a ha hPa

example (θ : ℝ) :
    (1 + Real.cos θ) / 2 * ((1 + Real.sin θ) / 2) = (1 + Real.cos θ + Real.sin θ) ^ 2 / 8 :=
  dirac_plane_mass θ

example (θ : ℝ) : 1 + Real.cos θ + Real.sin θ = 1 + √2 * Real.cos (θ - π / 4) :=
  dirac_plane_brannen θ

example (p μ E : ℝ) (hE : 0 < E) (hμ : 0 < μ) (h : p = μ) (hshell : E ^ 2 = p ^ 2 + μ ^ 2) :
    μ / E = Real.sin (π / 4) ∧ p / μ = 1 := equal_momentum_mass p μ E hE hμ h hshell

example (ψ : ℝ → ℂ) (k k₀ t : ℝ) :
    Complex.exp (I * (t * (k : ℂ) ^ 2)) *
        legShift (2 * k₀ * t)
          (legBoost (-k₀) (fun κ => Complex.exp (-(I * (t * (κ : ℂ) ^ 2))) * legBoost k₀ ψ κ)) k =
      Complex.exp (-(I * (t * (k₀ : ℂ) ^ 2))) * ψ k := sudden_stop_cycle ψ k k₀ t

example (k₀ t m2 : ℝ) :
    -(k₀ ^ 2 * t) + ((m2 + k₀ ^ 2) * t + k₀ * (2 * k₀ * t) - m2 * t) = k₀ * (2 * k₀ * t) :=
  sudden_stop_geometric k₀ t m2

example : ∫ k in (0 : ℝ)..1, (1 - k) = 1 / 2 := cell_area_chord

example : (1 / 2 : ℝ) < 2 / 3 ∧ (2 / 3 : ℝ) < π / 4 ∧ π / 4 < 1 := stop_paths_order

example (D : ℝ) : 2 * D / (1 + D ^ 2) ≤ 1 := chirp_max D

example (D : ℝ) : 2 * D / (1 + D ^ 2) = 1 ↔ D = 1 := chirp_max_iff D

example (D : ℝ) : HasDerivAt (fun x : ℝ => (x + x ^ 3 / 3) / 2) ((1 + D ^ 2) / 2) D :=
  barker_hasDerivAt D

example : ((1 : ℝ) + 1 ^ 3 / 3) / 2 = 2 / 3 := barker_latus_rectum

example (D : ℝ) : (1 + D ^ 2) / 2 * (1 + (1 - D ^ 2) / (1 + D ^ 2)) = 1 := kepler_conic D

example : 1 + √2 * Real.cos (π / 4) = 2 := square_far_vertex

example (θ : ℝ) :
    ((1 + √2 * Real.cos θ) ^ 2 + (1 + √2 * Real.cos (θ + 2 * π / 3)) ^ 2 +
        (1 + √2 * Real.cos (θ + 4 * π / 3)) ^ 2) /
      ((1 + √2 * Real.cos θ) + (1 + √2 * Real.cos (θ + 2 * π / 3)) +
        (1 + √2 * Real.cos (θ + 4 * π / 3))) = 1 + √2 * Real.cos (π / 4) := trine_fourth_point θ

/-- info: 'FHQM.anticommute_unbiased' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms anticommute_unbiased

/-- info: 'FHQM.sudden_stop_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sudden_stop_cycle

/-- info: 'FHQM.chirp_max_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chirp_max_iff

/-- info: 'FHQM.trine_fourth_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms trine_fourth_point
