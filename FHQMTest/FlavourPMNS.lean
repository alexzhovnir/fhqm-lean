import FHQM.FlavourPMNS
open FHQM

/-! The sum rules for `cos δ` derived from the equality of the `μ` and `τ` entries of a column. -/

example (t12 t13 t23 δ : ℝ) :
    Complex.normSq (pmns t12 t13 t23 δ 0 1) + Complex.normSq (pmns t12 t13 t23 δ 1 1) +
      Complex.normSq (pmns t12 t13 t23 δ 2 1) = 1 := pmns_col2_norm t12 t13 t23 δ

example (t12 t13 t23 δ : ℝ) :
    ∑ i, pmns t12 t13 t23 δ 0 i * (starRingEnd ℂ) (pmns t12 t13 t23 δ 1 i) = 0 :=
  pmns_rows_e_mu t12 t13 t23 δ

example {t12 t13 t23 δ a : ℝ}
    (h12 : t12 ∈ Set.Ioo 0 (Real.pi / 2)) (h13 : t13 ∈ Set.Ioo 0 (Real.pi / 2))
    (h23 : t23 ∈ Set.Ioo 0 (Real.pi / 2))
    (ha : Complex.normSq (pmns t12 t13 t23 δ 0 1) = a)
    (hμτ : Complex.normSq (pmns t12 t13 t23 δ 1 1) = Complex.normSq (pmns t12 t13 t23 δ 2 1)) :
    Real.cos δ = cosDeltaB1 a (Real.sin t13 ^ 2) (Real.sin t23 ^ 2) :=
  cosDelta_B1_of_mu_tau h12 h13 h23 ha hμτ

/-- info: 'FHQM.cosDelta_B1_of_mu_tau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cosDelta_B1_of_mu_tau

example {t12 t13 t23 δ : ℝ}
    (h12 : t12 ∈ Set.Ioo 0 (Real.pi / 2)) (h13 : t13 ∈ Set.Ioo 0 (Real.pi / 2))
    (h23 : t23 ∈ Set.Ioo 0 (Real.pi / 2))
    (hb : Complex.normSq (pmns t12 t13 t23 δ 0 0) = 2 / 3)
    (hμτ : Complex.normSq (pmns t12 t13 t23 δ 1 0) = Complex.normSq (pmns t12 t13 t23 δ 2 0)) :
    Real.cos δ = cosDeltaTM1 (Real.sin t13 ^ 2) (Real.sin t23 ^ 2) :=
  cosDelta_TM1_of_mu_tau h12 h13 h23 hb hμτ

/-- info: 'FHQM.cosDelta_TM1_of_mu_tau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cosDelta_TM1_of_mu_tau

/-! From the axes of the cube to the mixing angle and the phase. -/

example {t12 t13 t23 δ : ℝ}
    (h12 : t12 ∈ Set.Ioo 0 (Real.pi / 2)) (h13 : t13 ∈ Set.Ioo 0 (Real.pi / 2))
    (h23 : t23 ∈ Set.Ioo 0 (Real.pi / 2))
    (he : Complex.normSq (pmns t12 t13 t23 δ 0 1) = chargeWeight 1 (1, 0, 0))
    (hμ : Complex.normSq (pmns t12 t13 t23 δ 1 1) = chargeWeight omega (1, 0, 0))
    (hτ : Complex.normSq (pmns t12 t13 t23 δ 2 1) = chargeWeight (omega ^ 2) (1, 0, 0)) :
    Real.sin t12 ^ 2 = 1 / 3 / (1 - Real.sin t13 ^ 2) ∧
      Real.cos δ = cosDeltaB1 (1 / 3) (Real.sin t13 ^ 2) (Real.sin t23 ^ 2) :=
  cosDelta_TM2_of_cube h12 h13 h23 he hμ hτ

example {t12 t13 t23 δ : ℝ}
    (h12 : t12 ∈ Set.Ioo 0 (Real.pi / 2)) (h13 : t13 ∈ Set.Ioo 0 (Real.pi / 2))
    (h23 : t23 ∈ Set.Ioo 0 (Real.pi / 2))
    (he : Complex.normSq (pmns t12 t13 t23 δ 0 0) = chargeWeight 1 (0, 1, 1))
    (hμ : Complex.normSq (pmns t12 t13 t23 δ 1 0) = chargeWeight omega (0, 1, 1))
    (hτ : Complex.normSq (pmns t12 t13 t23 δ 2 0) = chargeWeight (omega ^ 2) (0, 1, 1)) :
    Real.sin t12 ^ 2 = 1 - 2 / 3 / (1 - Real.sin t13 ^ 2) ∧
      Real.cos δ = cosDeltaTM1 (Real.sin t13 ^ 2) (Real.sin t23 ^ 2) :=
  cosDelta_TM1_of_cube h12 h13 h23 he hμ hτ

/-- info: 'FHQM.cosDelta_TM1_of_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cosDelta_TM1_of_cube

/-! Any rotation: the two non-real states are a conjugate pair, so the same sum rule holds. -/

example (e : Fin 3 → ℂ) (n : Fin 3 → ℝ) :
    Complex.normSq (∑ i, (starRingEnd ℂ) (e i) * (n i : ℂ)) =
      Complex.normSq (∑ i, e i * (n i : ℂ)) := conj_pair_weight e n

example {t12 t13 t23 δ N : ℝ} (e : Fin 3 → ℂ) (n : Fin 3 → ℝ)
    (h12 : t12 ∈ Set.Ioo 0 (Real.pi / 2)) (h13 : t13 ∈ Set.Ioo 0 (Real.pi / 2))
    (h23 : t23 ∈ Set.Ioo 0 (Real.pi / 2))
    (he : Complex.normSq (pmns t12 t13 t23 δ 0 1) =
      ((0 : ℝ) * 0 + 1 * 1 + phi * 0) ^ 2 / ((0 ^ 2 + 1 ^ 2 + phi ^ 2) * (0 ^ 2 + 1 ^ 2 + 0 ^ 2)))
    (hμ : Complex.normSq (pmns t12 t13 t23 δ 1 1) =
      N * Complex.normSq (∑ i, e i * (n i : ℂ)))
    (hτ : Complex.normSq (pmns t12 t13 t23 δ 2 1) =
      N * Complex.normSq (∑ i, (starRingEnd ℂ) (e i) * (n i : ℂ))) :
    Real.sin t12 ^ 2 = 1 / (2 + phi) / (1 - Real.sin t13 ^ 2) ∧
      Real.cos δ = cosDeltaB1 (1 / (2 + phi)) (Real.sin t13 ^ 2) (Real.sin t23 ^ 2) :=
  cosDelta_golden_of_icosahedron e n h12 h13 h23 he hμ hτ

/-- info: 'FHQM.cosDelta_golden_of_icosahedron' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cosDelta_golden_of_icosahedron
