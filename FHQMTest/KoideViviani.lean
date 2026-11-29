import FHQM.KoideViviani
open FHQM Real

/-! The lepton spectrum in one triangle of unit height. -/

example (ρ θ : ℝ) :
    (1 / 3 + ρ * Real.cos θ) + (1 / 3 + ρ * Real.cos (θ + 2 * π / 3)) +
      (1 / 3 + ρ * Real.cos (θ + 4 * π / 3)) = 1 := viviani_sum ρ θ

example (ρ θ : ℝ) :
    (1 / 3 + ρ * Real.cos θ) ^ 2 + (1 / 3 + ρ * Real.cos (θ + 2 * π / 3)) ^ 2 +
      (1 / 3 + ρ * Real.cos (θ + 4 * π / 3)) ^ 2 = 1 / 3 + 3 / 2 * ρ ^ 2 := viviani_purity ρ θ

example (ρ θ : ℝ) (hρ : 0 ≤ ρ) :
    (1 / 3 + ρ * Real.cos θ) ^ 2 + (1 / 3 + ρ * Real.cos (θ + 2 * π / 3)) ^ 2 +
      (1 / 3 + ρ * Real.cos (θ + 4 * π / 3)) ^ 2 = 2 / 3 ↔ ρ = √2 / 3 := viviani_koide_iff ρ θ hρ

example : (√2 / 3 : ℝ) ^ 2 = 1 / 3 * (2 / 3) := koide_radius_geometric_mean

example : √2 * (√2 / 3) = 2 * (1 / 3 : ℝ) := koide_inner_square

example : √2 * (2 * (√2 / 3)) / 2 = (2 / 3 : ℝ) := koide_outer_square

example : (√2 / 3 : ℝ) ^ 2 - (1 / 3) ^ 2 = (1 / 3) ^ 2 := koide_chord

example : 1 / 3 + √2 / 3 * Real.cos (3 * π / 4) = 0 := viviani_massless

example (θ : ℝ) : 1 / 3 + √2 / 3 * Real.cos θ = (1 + √2 * Real.cos θ) / 3 := brannen_share θ

example : (√2 / 3 : ℝ) ^ 2 = 2 / 9 := spiral_point

example (N : ℝ) (hN : 1 ≤ N) : (√(N - 1) / N) ^ 2 = (N - 1) / N ^ 2 := spiral_generations N hN

example (v₀ v₁ v₂ : ℝ) (h₀ : 2 * v₀ - v₁ - v₂ = 1) (h₁ : 2 * v₁ - v₀ - v₂ = -1) :
    v₀ - v₁ = 2 / 3 := resistor_triangle v₀ v₁ v₂ h₀ h₁

example : (1 : ℝ) / (1 + 1 / 2 + 1 / 2) = 1 / 2 ∧ (1 / 2 : ℝ) / (1 + 1 / 2 + 1 / 2) = 1 / 4 :=
  lazy_walk

/-- info: 'FHQM.viviani_koide_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms viviani_koide_iff

/-- info: 'FHQM.viviani_purity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms viviani_purity

/-- info: 'FHQM.koide_radius_geometric_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms koide_radius_geometric_mean
