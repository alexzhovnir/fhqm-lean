/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.Lattice

/-!
# Projection of `E₈` to `(n, S)` (variant (a) of the design)

`core.tex`, section "Rigidity of admissible pairs": `f(x) = x₁ + x₂`, `g(x) = x₃ + x₄`,
`q = (f, g)`. In Lean the coordinates are `x 0, …, x 7`.

What is true (proved here):
* `f`, `g` are primitive (`f_primitive`, `g_primitive`) — with a different witness than
  the paper's (`paper_primitive_witness_wrong`);
* `q(E₈) ⊆ ℤ²` (`q_E8_integral`) and every boson pair is hit (`Bos_subset_q_D8`,
  the paper's corollary `cor:surj-even`).

What is false in `core.tex` (formal counter-theorems):
* `th:e8` (1): `x ∈ E₈^(0) ⇒ n ≡ S (mod 2)` — `q_D8_not_parity`;
* `th:e8` (2): `x ∈ E₈^(½) ⇒ (n, S) ∈ (ℤ + ½)²` — `q_E8_integral`, `q_E8_disjoint_Fer`;
* `th:e8` (3): the image has index 2 — in fact `q(D₈) = q(E₈) = ℤ²` (`q_D8_eq`, `q_E8_eq`);
* `prop:fermicoset`: the shift vector `(½,½,0,…,0)` is not in `E₈` and maps to `(1,0)`
  (`paper_shift_not_mem`).
For functionals that do give index 2 on all of `E₈`, see `FHQM.E8Alt`.
-/

namespace FHQM

theorem IsHalfOdd.add_halfOdd {x y : ℚ} : IsHalfOdd x → IsHalfOdd y → IsInt (x + y) := by
  rintro ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b + 1, by push_cast; ring⟩

theorem IsInt.add_halfOdd {x y : ℚ} : IsInt x → IsHalfOdd y → IsHalfOdd (x + y) := by
  rintro ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, by push_cast; ring⟩

theorem IsHalfOdd.add_int {x y : ℚ} (hx : IsHalfOdd x) (hy : IsInt y) : IsHalfOdd (x + y) := by
  rw [add_comm]; exact hy.add_halfOdd hx

theorem IsHalfOdd.neg {x : ℚ} : IsHalfOdd x → IsHalfOdd (-x) := by
  rintro ⟨a, rfl⟩; exact ⟨-a - 1, by push_cast; ring⟩

theorem not_isInt_and_isHalfOdd {x : ℚ} (h1 : IsInt x) (h2 : IsHalfOdd x) : False := by
  obtain ⟨k, rfl⟩ := h1; exact not_isHalfOdd_intCast k h2

/-- Integer points of `ℚ²`. -/
def IntPairs : Set (ℚ × ℚ) := {p | IsInt p.1 ∧ IsInt p.2}

/-- `D₈ = E₈^(0)`: integer vectors with even coordinate sum. -/
def D8 : AddSubgroup (Fin 8 → ℚ) where
  carrier := {x | (∀ i, IsInt (x i)) ∧ ∃ k : ℤ, ∑ i, x i = 2 * k}
  zero_mem' := ⟨fun _ => ⟨0, by simp⟩, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨hx, k, hk⟩ ⟨hy, l, hl⟩
    refine ⟨fun i => (hx i).add (hy i), k + l, ?_⟩
    simp only [Pi.add_apply, Finset.sum_add_distrib, hk, hl]; push_cast; ring
  neg_mem' := by
    rintro x ⟨hx, k, hk⟩
    refine ⟨fun i => (hx i).neg, -k, ?_⟩
    simp only [Pi.neg_apply, Finset.sum_neg_distrib, hk]; push_cast; ring

/-- The `E₈` lattice: integer or half-odd vectors with even coordinate sum. -/
def E8 : AddSubgroup (Fin 8 → ℚ) where
  carrier := {x | ((∀ i, IsInt (x i)) ∨ (∀ i, IsHalfOdd (x i))) ∧ ∃ k : ℤ, ∑ i, x i = 2 * k}
  zero_mem' := ⟨Or.inl fun _ => ⟨0, by simp⟩, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨hx, k, hk⟩ ⟨hy, l, hl⟩
    refine ⟨?_, k + l, ?_⟩
    · rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact Or.inl fun i => (hx i).add (hy i)
      · exact Or.inr fun i => (hx i).add_halfOdd (hy i)
      · exact Or.inr fun i => (hx i).add_int (hy i)
      · exact Or.inl fun i => (hx i).add_halfOdd (hy i)
    · simp only [Pi.add_apply, Finset.sum_add_distrib, hk, hl]; push_cast; ring
  neg_mem' := by
    rintro x ⟨hx, k, hk⟩
    refine ⟨?_, -k, ?_⟩
    · rcases hx with hx | hx
      · exact Or.inl fun i => (hx i).neg
      · exact Or.inr fun i => (hx i).neg
    · simp only [Pi.neg_apply, Finset.sum_neg_distrib, hk]; push_cast; ring

theorem D8_le_E8 : D8 ≤ E8 := fun _ ⟨hx, hs⟩ => ⟨Or.inl hx, hs⟩

/-- Integer vector as an element of `ℚ⁸`. -/
def intVec (v : Fin 8 → ℤ) : Fin 8 → ℚ := fun i => v i

theorem intVec_mem_D8 (v : Fin 8 → ℤ) (k : ℤ) (h : ∑ i, v i = 2 * k) : intVec v ∈ D8 := by
  refine ⟨fun i => ⟨v i, rfl⟩, k, ?_⟩
  simp only [intVec]; exact_mod_cast h

/-- `f(x) = x₁ + x₂` (paper indexing). -/
def f : (Fin 8 → ℚ) →+ ℚ where
  toFun x := x 0 + x 1
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply]; ring

/-- `g(x) = x₃ + x₄` (paper indexing). -/
def g : (Fin 8 → ℚ) →+ ℚ where
  toFun x := x 2 + x 3
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply]; ring

@[simp] theorem f_apply (x : Fin 8 → ℚ) : f x = x 0 + x 1 := rfl
@[simp] theorem g_apply (x : Fin 8 → ℚ) : g x = x 2 + x 3 := rfl

/-- `q = (f, g) : E₈ → ℚ²`. -/
def q (x : Fin 8 → ℚ) : ℚ × ℚ := (f x, g x)

theorem f_primitive : ∃ x ∈ E8, f x = 1 :=
  ⟨intVec ![1, 0, 1, 0, 0, 0, 0, 0],
    D8_le_E8 (intVec_mem_D8 _ 1 (by simp [Fin.sum_univ_eight])), by simp [intVec]⟩

theorem g_primitive : ∃ x ∈ E8, g x = 1 :=
  ⟨intVec ![0, 0, 1, 0, 1, 0, 0, 0],
    D8_le_E8 (intVec_mem_D8 _ 1 (by simp [Fin.sum_univ_eight])), by simp [intVec]⟩

/-- `core.tex` `lem:primitive` uses `e₁ - e₂`, but `f(e₁ - e₂) = 0`. -/
theorem paper_primitive_witness_wrong : f (intVec ![1, -1, 0, 0, 0, 0, 0, 0]) = 0 := by
  simp [intVec]

/-- Counterexample to `core.tex` `th:e8` (1). -/
theorem q_D8_not_parity :
    intVec ![1, 0, 0, 0, 1, 0, 0, 0] ∈ D8 ∧ q (intVec ![1, 0, 0, 0, 1, 0, 0, 0]) ∉ Bos := by
  refine ⟨intVec_mem_D8 _ 1 (by simp [Fin.sum_univ_eight]), ?_⟩
  rintro ⟨z, hz, hzeq⟩
  simp only [q, f_apply, g_apply, intVec, Prod.mk.injEq] at hzeq
  have h1 : z.1 = 1 := by exact_mod_cast (by simpa using hzeq.1.symm : (z.1 : ℚ) = 1)
  have h2 : z.2 = 0 := by exact_mod_cast (by simpa using hzeq.2.symm : (z.2 : ℚ) = 0)
  rw [mem_L, h1, h2] at hz
  exact absurd hz (by decide)

theorem q_E8_integral : ∀ x ∈ E8, IsInt (q x).1 ∧ IsInt (q x).2 := by
  rintro x ⟨hx | hx, -⟩
  · exact ⟨(hx 0).add (hx 1), (hx 2).add (hx 3)⟩
  · exact ⟨(hx 0).add_halfOdd (hx 1), (hx 2).add_halfOdd (hx 3)⟩

theorem IntPairs_subset_q_D8 : IntPairs ⊆ q '' D8 := by
  rintro p ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  refine ⟨intVec ![a, 0, b, 0, -(a + b), 0, 0, 0],
    intVec_mem_D8 _ 0 (by simp [Fin.sum_univ_eight]), ?_⟩
  ext <;> simp [q, intVec, ha, hb]

theorem q_D8_eq : q '' D8 = IntPairs := by
  apply le_antisymm
  · rintro p ⟨x, hx, rfl⟩; exact q_E8_integral x (D8_le_E8 hx)
  · exact IntPairs_subset_q_D8

theorem q_E8_eq : q '' E8 = IntPairs := by
  apply le_antisymm
  · rintro p ⟨x, hx, rfl⟩; exact q_E8_integral x hx
  · exact q_D8_eq ▸ Set.image_mono D8_le_E8

/-- `core.tex` `cor:surj-even` (true): every boson pair is in the image of `D₈`. -/
theorem Bos_subset_q_D8 : Bos ⊆ q '' D8 := by
  rintro p ⟨z, -, rfl⟩
  exact IntPairs_subset_q_D8 ⟨⟨z.1, rfl⟩, ⟨z.2, rfl⟩⟩

/-- No fermion pair `(ℤ+½)²` is in the image of `E₈` (refutes `th:e8` (2)). -/
theorem q_E8_disjoint_Fer : Disjoint (q '' E8) Fer := by
  rw [Set.disjoint_left]
  rintro p ⟨x, hx, rfl⟩ ⟨h1, -⟩
  exact not_isInt_and_isHalfOdd (q_E8_integral x hx).1 h1

theorem not_isInt_half : ¬ IsInt (1 / 2) := by
  rintro ⟨k, hk⟩
  have h : ((2 * k : ℤ) : ℚ) = 1 := by push_cast; linarith
  have : 2 * k = 1 := by exact_mod_cast h
  omega

/-- `core.tex` `prop:fermicoset`: the shift `(½,½,0,…,0)` is not in `E₈`
and `q` of it is `(1,0)`, not `(½,½)`. -/
theorem paper_shift_not_mem :
    ![1/2, 1/2, 0, 0, 0, 0, 0, 0] ∉ E8 ∧ q ![1/2, 1/2, 0, 0, 0, 0, 0, 0] = (1, 0) := by
  refine ⟨?_, by simp [q]; norm_num⟩
  rintro ⟨hx | hx, -⟩
  · exact not_isInt_half (by simpa using hx 0)
  · exact not_isHalfOdd_intCast 0 (by simpa using hx 2)

end FHQM
