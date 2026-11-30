/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.FlavourStarTetrahedron

/-!
# What a discrete symmetry conserves

Noether's theorem turns a *continuous* symmetry into a conserved current.  A finite symmetry group
(such as the 24 rotations of the star tetrahedron) has no infinitesimal generators and no current.
What it gives instead is a conserved *discrete charge* — the eigenvalue of the symmetry operation —
and selection rules.  For a linear symmetry `S` and any linear `H` commuting with it:

* `charge_conserved`: if `S v = c • v` then `S (H v) = c • H v` — `H` keeps the charge;
* `charge_conserved_iterate`: the same after any number of applications of `H`;
* `selection_rule`: if `S` preserves the inner product and `v`, `w` carry charges `a`, `b` with
  `conj b * a ≠ 1`, then `⟪w, H v⟫ = 0` — states of different charge are not connected;
* `unit_charges_differ`: for charges of modulus one, `conj b * a ≠ 1` just means `a ≠ b`;
* `parity_selection`: the real case with charges `+1` and `-1` (a two-fold rotation).

For the cube: the two-fold rotations give a parity `±1`; the three-fold rotation gives a charge
`1, ω, ω²` (`ω = e^{2πi/3}`), the "triality" of the flavour literature.
-/

namespace FHQM
open scoped InnerProductSpace ComplexConjugate

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

theorem charge_conserved (S H : E →ₗ[𝕜] E) (hc : ∀ v, S (H v) = H (S v)) {v : E} {c : 𝕜}
    (hv : S v = c • v) : S (H v) = c • H v := by
  rw [hc, hv, map_smul]

theorem charge_conserved_iterate (S H : E →ₗ[𝕜] E) (hc : ∀ v, S (H v) = H (S v)) {v : E} {c : 𝕜}
    (hv : S v = c • v) (n : ℕ) : S ((⇑H)^[n] v) = c • (⇑H)^[n] v := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact charge_conserved S H hc ih

theorem selection_rule (S H : E →ₗ[𝕜] E) (hS : ∀ x y, ⟪S x, S y⟫_𝕜 = ⟪x, y⟫_𝕜)
    (hc : ∀ v, S (H v) = H (S v)) {v w : E} {a b : 𝕜} (hv : S v = a • v) (hw : S w = b • w)
    (hne : conj b * a ≠ 1) : ⟪w, H v⟫_𝕜 = 0 := by
  have h := hS w (H v)
  rw [charge_conserved S H hc hv, hw, inner_smul_left, inner_smul_right] at h
  have h2 : (conj b * a - 1) * ⟪w, H v⟫_𝕜 = 0 := by linear_combination h
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd (sub_eq_zero.1 h3) hne
  · exact h3

theorem unit_charges_differ {a b : 𝕜} (hb : conj b * b = 1) (hab : a ≠ b) : conj b * a ≠ 1 := by
  intro h
  apply hab
  have h0 : conj b * (a - b) = 0 := by linear_combination h - hb
  rcases mul_eq_zero.1 h0 with h1 | h1
  · rw [h1, zero_mul] at hb
    exact absurd hb zero_ne_one
  · exact sub_eq_zero.1 h1

/-- Real case: an orthogonal symmetry with parities `+1` and `-1`. -/
theorem parity_selection {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (S H : F →ₗ[ℝ] F) (hS : ∀ x y, ⟪S x, S y⟫_ℝ = ⟪x, y⟫_ℝ) (hc : ∀ v, S (H v) = H (S v))
    {v w : F} (hv : S v = v) (hw : S w = -w) : ⟪w, H v⟫_ℝ = 0 := by
  refine selection_rule S H hS hc (a := 1) (b := -1) (by simpa using hv) (by simpa using hw) ?_
  simp
  norm_num

end FHQM
