import FHQM.KoideTwist
open FHQM Real HurwitzZeta

/-! `2/9` with a coefficient that is not free: zero-point energy of a sewn field. -/

example : riemannZeta (-1) = -1 / 12 := zeta_neg_one

example (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    hurwitzZeta (x : UnitAddCircle) (-1) + hurwitzZeta ((1 - x : ℝ) : UnitAddCircle) (-1) =
      ((x * (1 - x) - 1 / 6 : ℝ) : ℂ) := zero_point_twisted x hx

example :
    hurwitzZeta ((1 / 3 : ℝ) : UnitAddCircle) (-1) + hurwitzZeta ((2 / 3 : ℝ) : UnitAddCircle) (-1)
      - 2 * riemannZeta (-1) = 2 / 9 := zero_point_third

example :
    riemannZeta (-1) + hurwitzZeta ((1 / 3 : ℝ) : UnitAddCircle) (-1) +
      hurwitzZeta ((2 / 3 : ℝ) : UnitAddCircle) (-1) = 1 / 3 * riemannZeta (-1) :=
  triple_cover_modes

example : 1 / 3 * riemannZeta (-1) - 3 * riemannZeta (-1) = 2 / 9 := triple_cover_cost

example (c N : ℝ) : 1 / N * (-(c / 12)) - N * (-(c / 12)) = c / 12 * (N - 1 / N) := cover_cost c N

example : (1 : ℝ) / 12 * (3 - 1 / 3) = 2 / 9 := replica_three

example : (3 : ℝ) * ((1 : ℝ) / 12 * (3 - 1 / 3)) = 2 / 3 := sewn_units

example (N : ℕ) (hN : N ≠ 0) :
    ∑ k ∈ Finset.range N, (1 / 4 : ℝ) * (k / N) * (1 - k / N) = 1 / 24 * (N - 1 / N) :=
  permutation_twist_sum N hN

example (N : ℝ) (hN : 1 < N) : 1 / 12 * (N - 1 / N) = (N - 1) / N ^ 2 ↔ N = 3 :=
  replica_green_iff N hN

example (N : ℝ) (hN : 1 < N) : (N ^ 2 - 1) / (4 * N ^ 2) = (N - 1) / N ^ 2 ↔ N = 3 :=
  level_weight_iff N hN

example (ω : ℂ) (h : ω ^ 2 + ω + 1 = 0) (k : ℂ) :
    ω * (k * (2 + ω) / 3) = k * (2 + ω) / 3 - k := hex_fixed_points ω h k

example (ω : ℂ) (h : ω ^ 2 + ω + 1 = 0) : (1 - ω) * (1 - ω ^ 2) = 3 := hex_fixed_count ω h

example : ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 = 1 / 3 := mass_ramp_kinetic

example : 1 / 3 * (-2 * riemannZeta (-1)) - 3 * (-2 * riemannZeta (-1)) = -4 / 9 :=
  periodic_dirac_cover_cost

example (E₀ N : ℝ) : 1 / N * E₀ - N * E₀ = (1 / N - N) * E₀ := cover_cost_sector E₀ N

example (ρ : ℝ) (h : ρ ≠ 0) : 2 / 9 / (ρ / 3) * ρ = 2 / 3 := cone_scale_free ρ h

example (x : ℝ) : x * (1 - x) / (1 / 4) = 1 - (1 - 2 * x) ^ 2 := ramp_is_twist x

/-- info: 'FHQM.zero_point_twisted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zero_point_twisted

/-- info: 'FHQM.triple_cover_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms triple_cover_cost

/-- info: 'FHQM.triple_cover_modes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms triple_cover_modes

/-- info: 'FHQM.permutation_twist_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms permutation_twist_sum

/-- info: 'FHQM.replica_green_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms replica_green_iff
