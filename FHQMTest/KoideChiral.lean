import FHQM.KoideChiral

open FHQM.KoideChiral Matrix

/-! Tests for `FHQM.KoideChiral`: Koide's relation from a chiral (singlet/doublet) symmetry. -/

example (v : Fin 3 → ℝ) :
    v ⬝ᵥ (koideK *ᵥ v) = 2 / 3 * (v 0 + v 1 + v 2) ^ 2 - (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) :=
  koide_form v

example (H : Matrix (Fin 3) (Fin 3) ℝ) (hH : Hᵀ = H) (hanti : koideK * H = -(H * koideK))
    (v : Fin 3 → ℝ) (μ : ℝ) (hμ : μ ≠ 0) (hv : H *ᵥ v = μ • v) :
    v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 2 / 3 * (v 0 + v 1 + v 2) ^ 2 :=
  koide_of_chiral H hH hanti v μ hμ hv

example : koideK.trace = -1 := koideK_trace
example : koideK * koideK = 1 := koideK_sq

/-- info: 'FHQM.KoideChiral.chiral_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chiral_balance

/-- info: 'FHQM.KoideChiral.koide_of_chiral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms koide_of_chiral

example (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 2 / 3 * (x + y + z) ^ 2) :
    (x ^ 2 + y ^ 2 + z ^ 2) / 3 - ((x + y + z) / 3) ^ 2 = ((x + y + z) / 3) ^ 2 :=
  (koide_iff_variance_eq_mean_sq x y z).mp h

/-- info: 'FHQM.KoideChiral.koide_iff_variance_eq_mean_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms koide_iff_variance_eq_mean_sq
