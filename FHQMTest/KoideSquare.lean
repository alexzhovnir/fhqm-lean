import FHQM.KoideSquare
open FHQM Real

/-! Triangle and square in one circle; `2/9` from a sum over harmonics. -/

example (θ : ℝ) : √2 * (Real.cos θ + Real.cos (π / 4)) = 1 + √2 * Real.cos θ :=
  triangle_square_distance θ

example (θ c : ℝ) (hc : c ≠ 0) :
    ((Real.cos θ + c) ^ 2 + (Real.cos (θ + 2 * π / 3) + c) ^ 2 +
        (Real.cos (θ + 4 * π / 3) + c) ^ 2) /
      ((Real.cos θ + c) + (Real.cos (θ + 2 * π / 3) + c) + (Real.cos (θ + 4 * π / 3) + c)) ^ 2 =
      (1 + 1 / (2 * c ^ 2)) / 3 := polygon_side_ratio θ c hc

example (θ : ℝ) :
    ((Real.cos θ + Real.cos (π / 4)) ^ 2 + (Real.cos (θ + 2 * π / 3) + Real.cos (π / 4)) ^ 2 +
        (Real.cos (θ + 4 * π / 3) + Real.cos (π / 4)) ^ 2) /
      ((Real.cos θ + Real.cos (π / 4)) + (Real.cos (θ + 2 * π / 3) + Real.cos (π / 4)) +
        (Real.cos (θ + 4 * π / 3) + Real.cos (π / 4))) ^ 2 = 2 / 3 := square_side_koide θ

example : Real.cos (3 * π / 4) + Real.cos (π / 4) = 0 := common_vertex_massless

example (θ : ℝ) :
    Real.cos (θ + 2 * π / 3 + π / 12) + Real.cos (π / 4) =
      Real.cos (π / 4) - Real.cos (θ - π / 4) := dual_square_distance θ

example : 2 * π / 3 - 3 * (π / 4) = -(π / 12) := star_period

example (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun n : ℕ => (1 - Real.cos (2 * π * n * x)) / (π ^ 2 * (n : ℝ) ^ 2)) (x * (1 - x)) :=
  green_sum_parabola x hx

example :
    HasSum (fun n : ℕ => (1 - Real.cos (2 * π * n * (1 / 3))) / (π ^ 2 * (n : ℝ) ^ 2)) (2 / 9) :=
  green_sum_two_ninths

example (N : ℝ) (hN : N ≠ 0) : 1 / N * (1 - 1 / N) = (N - 1) / N ^ 2 := green_link_generations N hN

/-- info: 'FHQM.square_side_koide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms square_side_koide

/-- info: 'FHQM.green_sum_two_ninths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms green_sum_two_ninths

/-- info: 'FHQM.green_sum_parabola' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms green_sum_parabola
