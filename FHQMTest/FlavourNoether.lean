import FHQM.FlavourNoether
open FHQM
open scoped InnerProductSpace

example {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (S H : F →ₗ[ℝ] F) (hS : ∀ x y, ⟪S x, S y⟫_ℝ = ⟪x, y⟫_ℝ) (hc : ∀ v, S (H v) = H (S v))
    {v w : F} (hv : S v = v) (hw : S w = -w) : ⟪w, H v⟫_ℝ = 0 := parity_selection S H hS hc hv hw

/-- info: 'FHQM.selection_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms selection_rule
