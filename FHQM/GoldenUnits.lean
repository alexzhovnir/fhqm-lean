/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.Hyperbolic

/-!
# Units of `ℤ[φ]` and the choice `u = φ`

`core.tex`: lemma `lem:units`, theorem `th:phi`, principle of minimal step
(`subsec:min-step`).

Proven here (elementary, no Dirichlet unit theorem):
* `phi_le_of_unit`: every unit `ε > 1` of `ℤ[φ]` satisfies `ε ≥ φ`;
* `unit_pos_eq_zpow`: every positive unit is `φ^k`, `k ∈ ℤ`;
* `eq_phi_of_minimalStep`: the minimal-step postulate forces `u = φ`.

Postulates (explicit, see docstrings): `HyperbolicCompatible`, `MinimalStep`.
The paper's lemma `lem:units` ("compatibility with `M` ⇒ `u` is a unit of `K_t`") has no
proof in `core.tex`; here it is the postulate `HyperbolicCompatible`.
-/

namespace FHQM

/-- `x ∈ ℤ[θ] = ℤ + ℤθ` (for a quadratic integer `θ`). -/
def InZAdj (θ x : ℝ) : Prop := ∃ a b : ℤ, x = a + b * θ

/-- `x` is a unit of `ℤ[θ]`. -/
def IsUnitIn (θ x : ℝ) : Prop := InZAdj θ x ∧ ∃ y, InZAdj θ y ∧ x * y = 1

theorem inZAdj_phi_sq_iff {x : ℝ} : InZAdj (phi ^ 2) x ↔ InZAdj phi x := by
  rw [phi_sq]
  constructor
  · rintro ⟨a, b, rfl⟩; exact ⟨a + b, b, by push_cast; ring⟩
  · rintro ⟨a, b, rfl⟩; exact ⟨a - b, b, by push_cast; ring⟩

theorem isUnitIn_phi_sq_iff {x : ℝ} : IsUnitIn (phi ^ 2) x ↔ IsUnitIn phi x := by
  simp only [IsUnitIn, inZAdj_phi_sq_iff]

theorem InZAdj.mul {x y : ℝ} : InZAdj phi x → InZAdj phi y → InZAdj phi (x * y) := by
  rintro ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
  refine ⟨a * c + b * d, a * d + b * c + b * d, ?_⟩
  push_cast
  linear_combination (b : ℝ) * d * phi_sq

theorem inZAdj_one : InZAdj phi 1 := ⟨1, 0, by simp⟩

theorem IsUnitIn.mul {x y : ℝ} (hx : IsUnitIn phi x) (hy : IsUnitIn phi y) :
    IsUnitIn phi (x * y) := by
  obtain ⟨hx, x', hx', hxx⟩ := hx
  obtain ⟨hy, y', hy', hyy⟩ := hy
  exact ⟨hx.mul hy, x' * y', hx'.mul hy', by linear_combination y * y' * hxx + hyy⟩

theorem IsUnitIn.inv {x : ℝ} (hx : IsUnitIn phi x) : IsUnitIn phi x⁻¹ := by
  obtain ⟨hx, y, hy, hxy⟩ := hx
  have : x⁻¹ = y := by rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ (left_ne_zero_of_mul_eq_one hxy)]
                       rw [mul_comm]; exact hxy
  rw [this]
  exact ⟨hy, x, hx, by rw [mul_comm]; exact hxy⟩

theorem isUnitIn_one : IsUnitIn phi 1 := ⟨inZAdj_one, 1, inZAdj_one, one_mul 1⟩

theorem IsUnitIn.pow {x : ℝ} (hx : IsUnitIn phi x) (n : ℕ) : IsUnitIn phi (x ^ n) := by
  induction n with
  | zero => simpa using isUnitIn_one
  | succ n ih => rw [pow_succ]; exact ih.mul hx

theorem IsUnitIn.zpow {x : ℝ} (hx : IsUnitIn phi x) (k : ℤ) : IsUnitIn phi (x ^ k) := by
  cases k with
  | ofNat n => simpa using hx.pow n
  | negSucc n => rw [zpow_negSucc]; exact (hx.pow (n + 1)).inv

theorem phi_isUnit : IsUnitIn phi phi :=
  ⟨⟨0, 1, by simp⟩, phi - 1, ⟨-1, 1, by push_cast; ring⟩, by linear_combination phi_sq⟩

/-- `p + qφ = 0` with integers forces `p = q = 0` (irrationality of `φ`). -/
theorem int_lin_eq_zero {p q : ℤ} (h : (p : ℝ) + q * phi = 0) : p = 0 ∧ q = 0 := by
  by_cases hq : q = 0
  · subst hq; simp at h; exact ⟨by exact_mod_cast h, rfl⟩
  · exfalso
    apply Real.goldenRatio_irrational.ne_rational (-p) q
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    rw [eq_div_iff hq']
    push_cast
    linarith

theorem repr_unique {a b c d : ℤ} (h : (a : ℝ) + b * phi = c + d * phi) : a = c ∧ b = d := by
  have := int_lin_eq_zero (p := a - c) (q := b - d) (by push_cast; linarith)
  omega

/-- The norm of a unit `a + bφ` is `a² + ab - b² = ±1`. -/
theorem unit_norm {x : ℝ} (h : IsUnitIn phi x) (a b : ℤ) (hx : x = a + b * phi) :
    a ^ 2 + a * b - b ^ 2 = 1 ∨ a ^ 2 + a * b - b ^ 2 = -1 := by
  obtain ⟨-, y, ⟨c, d, rfl⟩, hxy⟩ := h
  rw [hx] at hxy
  have e : ((a * c + b * d : ℤ) : ℝ) + ((a * d + b * c + b * d : ℤ) : ℝ) * phi =
      ((1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * phi := by
    push_cast; linear_combination hxy - (b : ℝ) * d * phi_sq
  obtain ⟨h1, h2⟩ := repr_unique e
  have hN : (a ^ 2 + a * b - b ^ 2) * (c ^ 2 + c * d - d ^ 2) = 1 := by
    have key : (a ^ 2 + a * b - b ^ 2) * (c ^ 2 + c * d - d ^ 2) =
        (a * c + b * d) ^ 2 + (a * c + b * d) * (a * d + b * c + b * d) -
          (a * d + b * c + b * d) ^ 2 := by ring
    rw [key, h1, h2]; ring
  exact Int.eq_one_or_neg_one_of_mul_eq_one hN

/-- Every unit `ε > 1` of `ℤ[φ]` is at least `φ`: `φ` is the fundamental unit. -/
theorem phi_le_of_unit {ε : ℝ} (h : IsUnitIn phi ε) (h1 : 1 < ε) : phi ≤ ε := by
  obtain ⟨a, b, hab⟩ := h.1
  have hN := unit_norm h a b hab
  have hφ1 := one_lt_phi
  have hφ2 : phi < 2 := Real.goldenRatio_lt_two
  have hsq := phi_sq
  -- conjugate `ε' = a + b(1 - φ)` and `ε·ε' = N`
  set ε' : ℝ := a + b * (1 - phi) with hε'
  have hprod : ε * ε' = ((a ^ 2 + a * b - b ^ 2 : ℤ) : ℝ) := by
    rw [hab, hε']; push_cast; linear_combination (-(b : ℝ) ^ 2) * hsq
  have hbound : -1 < ε' ∧ ε' < 1 := by
    rcases hN with hN | hN <;> rw [hN] at hprod <;> push_cast at hprod <;>
      constructor <;> nlinarith
  -- `ε - ε' = b(2φ - 1) > 0`, so `b ≥ 1`
  have hb : 1 ≤ b := by
    have hdiff : ε - ε' = b * (2 * phi - 1) := by rw [hab, hε']; ring
    have : (0 : ℝ) < b * (2 * phi - 1) := by rw [← hdiff]; linarith [hbound.2]
    have : (0 : ℝ) < b := by
      by_contra hneg; have hneg := not_lt.mp hneg; nlinarith
    exact_mod_cast this
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  by_cases ha : 0 ≤ a
  · have haR : (0 : ℝ) ≤ a := by exact_mod_cast ha
    rw [hab]; nlinarith
  · exfalso
    have haR : (a : ℝ) ≤ -1 := by
      have : a ≤ -1 := by omega
      exact_mod_cast this
    have : ε' < -1 := by rw [hε']; nlinarith
    linarith [hbound.1]

/-- Every positive unit of `ℤ[φ]` is an integer power of `φ`. -/
theorem unit_pos_eq_zpow {ε : ℝ} (h : IsUnitIn phi ε) (h0 : 0 < ε) : ∃ k : ℤ, ε = phi ^ k := by
  set k := ⌊Real.logb phi ε⌋
  refine ⟨k, ?_⟩
  have hφ1 := one_lt_phi
  have hφ0 := phi_pos
  have hk1 : (k : ℝ) ≤ Real.logb phi ε := Int.floor_le _
  have hk2 : Real.logb phi ε < k + 1 := Int.lt_floor_add_one _
  have hlo : phi ^ k ≤ ε := by
    rw [← Real.rpow_intCast]
    calc phi ^ (k : ℝ) ≤ phi ^ (Real.logb phi ε) :=
          Real.rpow_le_rpow_of_exponent_le hφ1.le hk1
      _ = ε := Real.rpow_logb hφ0 hφ1.ne' h0
  have hhi : ε < phi ^ (k + 1) := by
    rw [← Real.rpow_intCast]
    calc ε = phi ^ (Real.logb phi ε) := (Real.rpow_logb hφ0 hφ1.ne' h0).symm
      _ < phi ^ ((k + 1 : ℤ) : ℝ) := by
          apply Real.rpow_lt_rpow_of_exponent_lt hφ1; push_cast; exact hk2
  have hpk : 0 < phi ^ k := zpow_pos hφ0 k
  set δ := ε * (phi ^ k)⁻¹ with hδ
  have hδu : IsUnitIn phi δ := h.mul (phi_isUnit.zpow k).inv
  have hδ1 : 1 ≤ δ := by rw [hδ, le_mul_inv_iff₀ hpk, one_mul]; exact hlo
  have hδφ : δ < phi := by
    rw [hδ, mul_inv_lt_iff₀ hpk]
    have := hhi
    rwa [zpow_add_one₀ hφ0.ne', mul_comm] at this
  rcases hδ1.lt_or_eq with hlt | heq
  · exact absurd (phi_le_of_unit hδu hlt) (not_le.mpr hδφ)
  · rw [hδ] at heq
    field_simp at heq
    linarith

/-- **Postulate** (`core.tex` `lem:units`, stated there without proof): the `n`-step `u`
is a unit of `ℤ[λ₊(M)]` for a hyperbolic `M` of minimal entropy. -/
def HyperbolicCompatible (u : ℝ) : Prop := ∃ M, MinimalEntropy M ∧ IsUnitIn (lam M) u

/-- **Postulate** (`core.tex` `subsec:min-step`, principle of minimal step): `u > 1` is the
smallest unit `> 1` of `ℤ[λ₊(M)]` for a hyperbolic `M` of minimal entropy. -/
def MinimalStep (u : ℝ) : Prop :=
  ∃ M, MinimalEntropy M ∧ IsUnitIn (lam M) u ∧ 1 < u ∧
    ∀ ε, IsUnitIn (lam M) ε → 1 < ε → u ≤ ε

theorem MinimalStep.hyperbolicCompatible {u : ℝ} (h : MinimalStep u) :
    HyperbolicCompatible u := by
  obtain ⟨M, hM, hu, -⟩ := h; exact ⟨M, hM, hu⟩

/-- `core.tex` `th:phi`: the minimal-step postulate forces `u = φ`. -/
theorem eq_phi_of_minimalStep {u : ℝ} (h : MinimalStep u) : u = phi := by
  obtain ⟨M, hM, hu, hu1, hmin⟩ := h
  rw [lam_of_minimal hM] at hu hmin
  rw [isUnitIn_phi_sq_iff] at hu
  apply le_antisymm
  · exact hmin phi (isUnitIn_phi_sq_iff.2 phi_isUnit) one_lt_phi
  · exact phi_le_of_unit hu hu1

theorem minimalStep_phi : MinimalStep phi := by
  refine ⟨M0, M0_minimal, ?_, one_lt_phi, ?_⟩
  · rw [lam_of_minimal M0_minimal, isUnitIn_phi_sq_iff]; exact phi_isUnit
  · intro ε hε h1
    rw [lam_of_minimal M0_minimal, isUnitIn_phi_sq_iff] at hε
    exact phi_le_of_unit hε h1

end FHQM
