import FHQM.KoideSpin
open FHQM Complex Matrix ComplexConjugate

/-! Three axes of the cube for spin ½: the Gram matrix, Koide's `√2` and the angle `π/12`. -/

example (m n : ℝ × ℝ × ℝ) :
    (spinProj m * spinProj n).trace =
      (((1 + (m.1 * n.1 + m.2.1 * n.2.1 + m.2.2 * n.2.2)) / 2 : ℝ) : ℂ) := spinProj_overlap m n

example :
    (spinProj (1, 0, 0) * spinProj (0, 1, 0)).trace = 1 / 2 ∧
      (spinProj (0, 1, 0) * spinProj (0, 0, 1)).trace = 1 / 2 ∧
      (spinProj (0, 0, 1) * spinProj (1, 0, 0)).trace = 1 / 2 := cube_axes_unbiased

example (s₁ s₂ s₃ : ℝ) :
    (spinProj (s₁, 0, 0) * spinProj (0, s₂, 0) * spinProj (0, 0, s₃)).trace =
      ⟨1 / 4, s₁ * s₂ * s₃ / 4⟩ := octant_phase s₁ s₂ s₃

/-- info: 'FHQM.spinProj_triple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spinProj_triple

example (v : ℝ × ℝ × ℝ) :
    (spinProj (v.1, 0, 0) * spinProj (0, v.2.1, 0) * spinProj (0, 0, v.2.2)).trace =
      ⟨1 / 4, parity3 v / 4⟩ := octant_phase_parity v

example : Complex.normSq spinEta = 1 / 2 := spinEta_normSq
example : spinEta ^ 3 = ⟨1 / 4, 1 / 4⟩ := spinEta_cube
example : spinEta = ⟨Real.cos (Real.pi / 12) / √2, Real.sin (Real.pi / 12) / √2⟩ := spinEta_polar

example : spinKetsᴴ * spinKets = circ 1 spinEta (conj spinEta) := spinKets_gram

/-- info: 'FHQM.spinKets_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spinKets_gram

example : spinKets * spinKetsᴴ = spinProj (0, 0, 1) + spinProj (1, 0, 0) + spinProj (0, 1, 0) :=
  spinKets_frame

example : spinKets *ᵥ ![1, omega, omega ^ 2] = 0 := spinKets_dependent

/-- info: 'FHQM.spinKets_dependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spinKets_dependent

example :
    circ 1 spinEta (conj spinEta) *ᵥ ![1, 1, 1 ^ 2] = (((3 + √3) / 2 : ℝ) : ℂ) • ![1, 1, 1 ^ 2] ∧
      circ 1 spinEta (conj spinEta) *ᵥ ![1, omega, omega ^ 2] = 0 ∧
      circ 1 spinEta (conj spinEta) *ᵥ ![1, omega ^ 2, (omega ^ 2) ^ 2] =
        (((3 - √3) / 2 : ℝ) : ℂ) • ![1, omega ^ 2, (omega ^ 2) ^ 2] := spin_gram_spectrum

/-- info: 'FHQM.spin_gram_spectrum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spin_gram_spectrum

example : koideQ ((3 + √3) / 2) 0 ((3 - √3) / 2) = 2 / 3 := spin_gram_koide

example (a b c : ℂ) :
    3 * (!![1, a, conj c; conj a, 1, b; c, conj b, 1] *
        !![1, a, conj c; conj a, 1, b; c, conj b, 1]).trace
      = 2 * (!![1, a, conj c; conj a, 1, b; c, conj b, 1] : Matrix (Fin 3) (Fin 3) ℂ).trace ^ 2 ↔
      Complex.normSq a + Complex.normSq b + Complex.normSq c = 3 / 2 := gram_koide_iff a b c

/-- info: 'FHQM.gram_koide_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gram_koide_iff

example (b : ℂ) (hb : Complex.normSq b = 1 / 2) :
    (circ 1 b (conj b)).det = ((2 * (b ^ 3).re - 1 / 2 : ℝ) : ℂ) := unbiased_det b hb

example (φ : ℝ) :
    (circ 1 (unbiasedB φ) (conj (unbiasedB φ))).det =
      ((√2 / 2 * Real.cos (3 * φ) - 1 / 2 : ℝ) : ℂ) := unbiased_det_angle φ

example (φ : ℝ) :
    (circ 1 (unbiasedB φ) (conj (unbiasedB φ))).det = 0 ↔ Real.cos (3 * φ) = √2 / 2 :=
  unbiased_singular_iff φ

/-- info: 'FHQM.unbiased_singular_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unbiased_singular_iff

example : spinEta = unbiasedB (Real.pi / 12) := spinEta_eq_unbiasedB
example : 0 < √2 / 2 * Real.cos (3 * (2 / 9)) - 1 / 2 := lepton_flux_inside

/-- info: 'FHQM.lepton_flux_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lepton_flux_inside

example : Real.tan (Real.pi / 12) = 2 - √3 := tan_pi_div_twelve
example : (3 - √3) / 2 / ((3 + √3) / 2) = Real.tan (Real.pi / 12) := massless_ratio_tan
example : ((3 - √3) / 2) ^ 2 / ((3 + √3) / 2) ^ 2 = (2 - √3) / (2 + √3) := massless_mass_ratio
example : (3 + √3) / 2 / 3 = (1 + 1 / √3) / 2 ∧ (3 - √3) / 2 / 3 = (1 - 1 / √3) / 2 :=
  massless_weights

/-- info: 'FHQM.massless_mass_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms massless_mass_ratio

example (a b : ℝ) : xRot a * xRot b = xRot (a + b) := xRot_mul a b
example : xRot (Real.pi / 12) * xRot (Real.pi / 12) * xRot (Real.pi / 12) = xRot (Real.pi / 4) :=
  xRot_cube
example : xRot (Real.pi / 4) * spinProj (0, 0, 1) * (xRot (Real.pi / 4))ᴴ = spinProj (0, -1, 0) :=
  xRot_quarter_axes

/-- info: 'FHQM.xRot_quarter_axes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms xRot_quarter_axes
