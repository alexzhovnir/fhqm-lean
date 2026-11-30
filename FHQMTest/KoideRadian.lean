import FHQM.KoideRadian
open FHQM Real

/-! Where one radian comes out by itself. -/

example : ∫ ϑ in (0 : ℝ)..(π / 2), Real.sin ϑ = 1 := hemisphere_height

example : ∫ ϑ in (0 : ℝ)..(π / 2), ϑ * Real.sin ϑ = 1 := hemisphere_mean_angle

example (c : ℝ) : ∫ ϑ in (0 : ℝ)..(π / 2), c * (ϑ * Real.sin ϑ) = c := quarter_nutation c

example (N σ : ℝ) (hN : N ≠ 0) : 2 * π / N / (2 * π) * σ = σ / N := twist_phase_per_radian N σ hN

example : ∫ ϑ in (0 : ℝ)..(π / 2), 2 * (1 / 3 : ℝ) * (ϑ * Real.sin ϑ) = 2 / 3 :=
  quarter_nutation_twist

example (s : ℝ) : 1 - s ^ 2 ≤ Real.cos s ^ 2 := zeno_parabola_le s

example : 1 - (1 / √2 : ℝ) ^ 2 = 1 / 2 := zeno_half

example : Real.cos (π / 4) ^ 2 = 1 / 2 := rabi_half

example : ∫ s in (0 : ℝ)..1, (1 - s ^ 2) = 2 / 3 := zeno_area

example (E t : ℝ) :
    ‖((1 / √2 : ℝ) : ℂ) * Complex.exp (-(Complex.I * ((E * t : ℝ) : ℂ)))‖ = 1 / √2 :=
  chiral_rest_modulus E t

example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫ ρ in a..b, (2 / 3 : ℝ) * ρ⁻¹ = 2 / 3 * Real.log (b / a) := cone_front_phase a b ha hb

/-- info: 'FHQM.hemisphere_mean_angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hemisphere_mean_angle

/-- info: 'FHQM.quarter_nutation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms quarter_nutation

/-- info: 'FHQM.chiral_rest_modulus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chiral_rest_modulus
