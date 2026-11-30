import FHQM.KoidePotential
open FHQM

/-! Koide's superpotential: it gives the relation, leaves the angle free, and the controls. -/

example (μ κ x y z : ℝ) : HasDerivAt (fun t => koideW μ κ t y z) (koideF μ κ x y z) x :=
  koideW_hasDerivAt μ κ x y z

example {μ κ x y z : ℝ} (hκ : κ ≠ 0) (hμ : μ ≠ 0) (hxy : x ≠ y)
    (h1 : koideF μ κ x y z = 0) (h2 : koideF μ κ y x z = 0) (h3 : koideF μ κ z y x = 0) :
    koideQ x y z = 2 / 3 := koide_of_superpotential_Q hκ hμ hxy h1 h2 h3

/-- info: 'FHQM.koide_of_superpotential_Q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms koide_of_superpotential_Q

example {μ κ x y z : ℝ} (hμ : μ = -κ * (x + y + z))
    (hK : x ^ 2 + y ^ 2 + z ^ 2 = 2 / 3 * (x + y + z) ^ 2) :
    koideF μ κ x y z = 0 ∧ koideF μ κ y x z = 0 ∧ koideF μ κ z y x = 0 :=
  koide_superpotential_flat hμ hK

example {μ κ γ x y z : ℝ} (hγ : γ ≠ 0)
    (h1 : koideF μ κ x y z + γ * koideG x y z = 0)
    (h2 : koideF μ κ y x z + γ * koideG y x z = 0)
    (h3 : koideF μ κ z x y + γ * koideG z x y = 0) :
    x = y ∨ x = z ∨ y = z := flux_term_forces_degeneracy hγ h1 h2 h3

/-- info: 'FHQM.flux_term_forces_degeneracy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms flux_term_forces_degeneracy

example {A B C D x y z : ℝ} (hB : B ≠ 0) (hD : D ≠ 0) (hxy : x ≠ y)
    (h1 : genF A B C D x y z = 0) (h2 : genF A B C D y x z = 0) (h3 : genF A B C D z x y = 0) :
    koideQ x y z = 2 * A / B - 3 * C / D := general_even_Q hB hD hxy h1 h2 h3

/-- info: 'FHQM.general_even_Q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms general_even_Q

example {m lam c σ p e : ℝ} (hc : c ≠ 0) (hσ : σ ≠ 0) (hd : p ≠ 0 ∨ e ≠ 0)
    (h1 : 2 * σ * (m + lam * (σ ^ 2 + p ^ 2 + e ^ 2) + c * (p ^ 2 + e ^ 2)) = 0)
    (h2 : 2 * p * (m + lam * (σ ^ 2 + p ^ 2 + e ^ 2) + c * σ ^ 2) = 0)
    (h3 : 2 * e * (m + lam * (σ ^ 2 + e ^ 2 + p ^ 2) + c * σ ^ 2) = 0) :
    p ^ 2 + e ^ 2 = σ ^ 2 ∧ (2 * lam + c) * σ ^ 2 = -m := koide_of_potential hc hσ hd h1 h2 h3

example {x y z : ℝ} (h : x + y + z ≠ 0) :
    koideQ x y z = 2 / 3 ↔
      ((x - y) / √2) ^ 2 + ((x + y - 2 * z) / √6) ^ 2 = ((x + y + z) / √3) ^ 2 :=
  koide_iff_doublet_eq_singlet h
