import FHQM.KoideSecond
open FHQM Complex Matrix ComplexConjugate

/-! The second number of the lepton spectrum: Sumino's vacuum, Koide's `κ`, two readings. -/

example (s x : ℝ) (h : s ^ 2 + x ^ 2 = 1) :
    koideQ (sumV1 s x) (sumV2 x) (sumV3 s x) = 2 / 3 := sumino_koide s x h

example (δ : ℝ) :
    √6 * sumV3 (Real.cos (Real.pi / 6 - δ)) (Real.sin (Real.pi / 6 - δ)) = 1 + √2 * Real.cos δ ∧
      √6 * sumV1 (Real.cos (Real.pi / 6 - δ)) (Real.sin (Real.pi / 6 - δ)) =
        1 + √2 * Real.cos (δ + 2 * Real.pi / 3) ∧
      √6 * sumV2 (Real.sin (Real.pi / 6 - δ)) = 1 + √2 * Real.cos (δ + 4 * Real.pi / 3) :=
  sumino_brannen δ

/-- info: 'FHQM.sumino_brannen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sumino_brannen

example (s x : ℝ) : sumV3 s x - sumV1 s x = s := sumino_dipole s x

example (u b w : ℝ) :
    suminoPhi u b w *ᵥ ![1, I, 0] = (((u + b : ℝ) : ℂ)) • ![1, I, 0] ∧
      suminoPhi u b w *ᵥ ![1, -I, 0] = (((u - b : ℝ) : ℂ)) • ![1, -I, 0] ∧
      suminoPhi u b w *ᵥ ![0, 0, 1] = ((w : ℝ) : ℂ) • ![0, 0, 1] := suminoPhi_eigen u b w

example (u b w : ℝ) :
    (suminoPhi u b w * (suminoPhi u b w)ᵀ * (suminoPhi u b w).map conj
        * (suminoPhi u b w)ᴴ).trace = ⟨2 * (u ^ 2 - b ^ 2) ^ 2 + w ^ 4, 0⟩ :=
  suminoPhi_potential u b w

/-- info: 'FHQM.suminoPhi_potential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms suminoPhi_potential

example (s x : ℝ) (h : s ^ 2 + x ^ 2 = 1) :
    sumV2 x ^ 4 + 2 * (sumV1 s x * sumV3 s x) ^ 2 = suminoF x := sumino_potential s x h

example (x₀ : ℝ) (hx : 8 * x₀ ^ 3 + 4 * x₀ - √2 = 0) (y : ℝ) : suminoF x₀ ≤ suminoF y :=
  sumino_minimum x₀ hx y

example (x₀ : ℝ) (hx : 8 * x₀ ^ 3 + 4 * x₀ - √2 = 0) (y : ℝ) (hy : suminoF y = suminoF x₀) :
    y = x₀ := sumino_minimum_unique x₀ hx y hy

/-- info: 'FHQM.sumino_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sumino_minimum

example (x : ℝ) (hx : 8 * x ^ 3 + 4 * x - √2 = 0) : 0.2997 < x ∧ x < 0.2998 :=
  sumino_root_bounds x hx

example :
    0.2967 < Real.sin (Real.pi / 6 - 2 / 9) ∧ Real.sin (Real.pi / 6 - 2 / 9) < 0.2969 :=
  lepton_x_bounds

/-- info: 'FHQM.lepton_x_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lepton_x_bounds

example (θ : ℝ) :
    (1 + √2 * Real.cos θ) * (1 + √2 * Real.cos (θ + 2 * Real.pi / 3))
        * (1 + √2 * Real.cos (θ + 4 * Real.pi / 3))
      / ((1 + √2 * Real.cos θ) + (1 + √2 * Real.cos (θ + 2 * Real.pi / 3))
        + (1 + √2 * Real.cos (θ + 4 * Real.pi / 3))) ^ 3
      = (√2 / 2 * Real.cos (3 * θ) - 1 / 2) / 27 := koide_kappa θ

example (θ : ℝ) :
    (√2 / 2 * Real.cos (3 * θ) - 1 / 2) / 27 = 1 / 486 ↔ Real.cos (3 * θ) = 5 * √2 / 9 :=
  koide_kappa_iff θ

/-- info: 'FHQM.koide_kappa_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms koide_kappa_iff

example (δ : ℝ) :
    circ 1 (unbiasedB δ) (conj (unbiasedB δ)) =
      1 + ((√2 / 2 * Real.cos δ : ℝ) : ℂ) • quadM + ((√2 / 2 * Real.sin δ : ℝ) : ℂ) • dipM :=
  circ_dipole_quadrupole δ

example (x y z : ℂ) : dipM *ᵥ ![x, y, z] = I • ![y - z, z - x, x - y] := dipM_rotation x y z
example : dipM = I • (cycP - cycPᵀ) := dipM_eq
example : dipMᵀ = -dipM := dipM_transpose
example : dipMᴴ = dipM := dipM_hermitian

/-- info: 'FHQM.circ_dipole_quadrupole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms circ_dipole_quadrupole

example :
    ((1 / 3 : ℂ) • (spinProj (1, 0, 0) + spinProj (0, 1, 0) + spinProj (0, 0, 1))).trace = 1 ∧
      (((1 / 3 : ℂ) • (spinProj (1, 0, 0) + spinProj (0, 1, 0) + spinProj (0, 0, 1))) *
        ((1 / 3 : ℂ) • (spinProj (1, 0, 0) + spinProj (0, 1, 0) + spinProj (0, 0, 1)))).trace
        = 2 / 3 := spin_mixture_purity
