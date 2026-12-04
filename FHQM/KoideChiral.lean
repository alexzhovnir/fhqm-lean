/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import Mathlib

/-!
# Koide's relation as a chiral (sublattice) symmetry

`K = 2|s⟩⟨s| - 1` is `+1` on the democratic singlet `s = (1,1,1)/√3` and `-1` on the doublet.
For `v = (√m_e, √m_μ, √m_τ)` one has `v ⬝ K v = (2/3)(Σ v)² - Σ v²`, so Koide's `Q = 2/3` is
`v ⬝ K v = 0`: equal weight on the two sectors.

Main statement: if a symmetric `H` anticommutes with a symmetric `K`, then every eigenvector of
`H` with nonzero eigenvalue has `v ⬝ K v = 0` (like a nonzero-energy state of a bipartite lattice,
which sits equally on both sublattices). With the Koide `K` this gives `Q = 2/3` exactly.
-/

namespace FHQM.KoideChiral

open Matrix

variable {n : Type*} [Fintype n]

/-- Nonzero modes of an operator anticommuting with `K` have zero `K`-expectation. -/
theorem chiral_balance (K H : Matrix n n ℝ) (hH : Hᵀ = H)
    (hanti : K * H = -(H * K)) (v : n → ℝ) (μ : ℝ) (hμ : μ ≠ 0)
    (hv : H *ᵥ v = μ • v) : v ⬝ᵥ (K *ᵥ v) = 0 := by
  have h1 : v ⬝ᵥ (K *ᵥ (H *ᵥ v)) = μ * (v ⬝ᵥ (K *ᵥ v)) := by
    rw [hv, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  have h2 : v ⬝ᵥ (K *ᵥ (H *ᵥ v)) = -(μ * (v ⬝ᵥ (K *ᵥ v))) := by
    rw [Matrix.mulVec_mulVec, hanti, Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← hH, Matrix.vecMul_transpose, hv, smul_dotProduct, smul_eq_mul]
  have : μ * (v ⬝ᵥ (K *ᵥ v)) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hμ
  · exact h

/-- The Koide chirality on three flavours. -/
noncomputable def koideK : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-1/3, 2/3, 2/3; 2/3, -1/3, 2/3; 2/3, 2/3, -1/3]

theorem koideK_transpose : koideK.transpose = koideK := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [koideK]

theorem koideK_sq : koideK * koideK = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [koideK, Matrix.mul_apply, Fin.sum_univ_three] <;>
    norm_num

theorem koide_form (v : Fin 3 → ℝ) :
    v ⬝ᵥ (koideK *ᵥ v) = 2 / 3 * (v 0 + v 1 + v 2) ^ 2 - (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
  simp [koideK, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- Koide from chirality: any nonzero mode of an operator anticommuting with `koideK`
satisfies `Σ v² = (2/3)(Σ v)²`, i.e. `Q = 2/3` when `v` is read as `(√m_k)`. -/
theorem koide_of_chiral (H : Matrix (Fin 3) (Fin 3) ℝ) (hH : Hᵀ = H)
    (hanti : koideK * H = -(H * koideK)) (v : Fin 3 → ℝ) (μ : ℝ) (hμ : μ ≠ 0)
    (hv : H *ᵥ v = μ • v) :
    v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 2 / 3 * (v 0 + v 1 + v 2) ^ 2 := by
  have := chiral_balance koideK H hH hanti v μ hμ hv
  rw [koide_form] at this
  linarith

/-- No three-level operator can make every state of a basis Koide-balanced:
the `K`-expectations over an orthonormal basis sum to `Tr K = -1`. -/
theorem koideK_trace : koideK.trace = -1 := by
  simp [koideK, Matrix.trace, Fin.sum_univ_three]; norm_num

/-- Koide's relation is equivalent to "spread = mean" for the three square roots:
population variance `Σx²/3 − μ²` equals `μ²`, where `μ = Σx/3`. -/
theorem koide_iff_variance_eq_mean_sq (x y z : ℝ) :
    x ^ 2 + y ^ 2 + z ^ 2 = 2 / 3 * (x + y + z) ^ 2 ↔
      (x ^ 2 + y ^ 2 + z ^ 2) / 3 - ((x + y + z) / 3) ^ 2 = ((x + y + z) / 3) ^ 2 := by
  constructor <;> intro h <;> nlinarith [h]

end FHQM.KoideChiral
