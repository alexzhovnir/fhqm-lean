import FHQM.KoideNeutrino
open FHQM Real

/-! One conic for both lepton sectors. -/

example (e : ℝ) : ((e + 1) + (e - 1)) / ((e + 1) - (e - 1)) = e := alikhanov_conic e

example (e : ℝ) (he : e ≠ 0) :
    ((e - 1) ^ 2 + (e + 1) ^ 2) / ((e - 1) + (e + 1)) ^ 2 = (1 + 1 / e ^ 2) / 2 :=
  alikhanov_ratio e he

example (e : ℝ) (he : e ≠ 0) : (1 + 1 / e ^ 2) / 2 = 3 / 4 ↔ e ^ 2 = 2 := alikhanov_koide_iff e he

example (e : ℝ) (he : e ≠ 0) : (1 + e ^ 2 / 2) / 3 = 2 / 3 ↔ (1 + 1 / e ^ 2) / 2 = 3 / 4 :=
  koide_alikhanov_same e he

example (θ : ℝ) : 1 - √2 ≤ 1 + √2 * Real.cos θ ∧ 1 + √2 * Real.cos θ ≤ 1 + √2 := brannen_range θ

example : (1 + √2) ^ 2 - 2 * (1 + √2) - 1 = 0 ∧ (1 - √2) ^ 2 - 2 * (1 - √2) - 1 = 0 := silver_eigen

example (θ : ℝ) :
    2 * Real.cos (θ / 2) ^ 2 + 2 * Real.cos (θ / 2) * Real.sin (θ / 2) =
      1 + Real.cos θ + Real.sin θ := silver_operator_mean θ

example : (√2 - 1) / (√2 + 1) = 3 - 2 * √2 := silver_mass_ratio

example : (√2 - 1) ^ 4 = 17 - 12 * √2 := silver_fourth

example : (1 - Real.cos (π / 4)) / (1 + Real.cos (π / 4)) = 3 - 2 * √2 := sagitta_ratio

example (N : ℝ) (hN : N ≠ 0) : (1 / N + 1) / 2 = (N + 1) / (2 * N) := midpoint_rule N hN

example (N : ℝ) (hN : N ≠ 0) : (N + N * (N - 1) * (1 / 2)) / N ^ 2 = (N + 1) / (2 * N) :=
  gram_midpoint N hN

example (c : ℝ) :
    (1 + c) ^ 2 - 2 * (1 + c) + (1 - c ^ 2) = 0 ∧ (1 - c) ^ 2 - 2 * (1 - c) + (1 - c ^ 2) = 0 :=
  gram_two_eigen c

example : (1 - 1 / √2) / (1 + 1 / √2) = 3 - 2 * √2 := gram_two_unbiased

example (N : ℝ) (hN : N ≠ 0) : 1 / N + (1 - 1 / N) * (1 / 2) = (N + 1) / (2 * N) :=
  bloch_midpoint N hN

example (n : ℝ) (hn : n ≠ 0) : (1 + 10 / n / 2) / 3 = (n + 5) / (3 * n) := overlap_tenths n hn

/-- info: 'FHQM.koide_alikhanov_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms koide_alikhanov_same

/-- info: 'FHQM.sagitta_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sagitta_ratio

/-- info: 'FHQM.silver_operator_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms silver_operator_mean
