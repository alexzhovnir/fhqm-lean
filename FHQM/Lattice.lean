/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.Basic

/-!
# Lattice of quantum numbers `(n, S)`

* `L ⊆ ℤ²` — boson pairs, `n ≡ S (mod 2)` (`core.tex`, axiom `ax:lattice`), index 2.
* `Lam ⊆ ℚ²` — the group `{(a,b) | 2a ∈ ℤ, a - b ∈ ℤ} = ℤ² ∪ ((½,½) + ℤ²)`.
  This is the smallest group containing bosons and fermions; the paper's
  domain `A_bos ∪ A_fer` is not closed under addition
  (`bos_union_fer_not_addClosed`), so log-additivity is posed on `Lam`
  (design §4a.2).
* `Fer` — fermion pairs `(ℤ + ½)²`.

Discrepancy with `core.tex` (`prop:basis-inv`): `L` is **not** invariant under all
of `SL(2,ℤ)`; see `sl2_mapsTo_L_iff`, `sl2_not_mapsTo_L`.
-/

namespace FHQM

/-- Parity class `n - S mod 2`. -/
def parity : ℤ × ℤ →+ ZMod 2 :=
  (Int.castAddHom (ZMod 2)).comp (AddMonoidHom.fst ℤ ℤ - AddMonoidHom.snd ℤ ℤ)

/-- Boson lattice `L = {(n,S) ∈ ℤ² | n ≡ S mod 2}`. -/
def L : AddSubgroup (ℤ × ℤ) := parity.ker

theorem mem_L {p : ℤ × ℤ} : p ∈ L ↔ Even (p.1 - p.2) := by
  simp only [L, parity, AddMonoidHom.mem_ker, AddMonoidHom.coe_comp, Function.comp_apply,
    AddMonoidHom.sub_apply, AddMonoidHom.coe_fst, AddMonoidHom.coe_snd, Int.coe_castAddHom,
    even_iff_two_dvd]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd _ 2

theorem parity_surjective : Function.Surjective parity := by
  intro z
  refine ⟨((z.val : ℤ), 0), ?_⟩
  simp [parity]

/-- `L` has index 2 in `ℤ²`. -/
theorem L_index : L.index = 2 := by
  rw [L, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr parity_surjective]
  simp

/-- `T ∈ SL(2,ℤ)` acting on a column vector `(n, S)`. -/
def sl2Act (T : Matrix.SpecialLinearGroup (Fin 2) ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (T 0 0 * p.1 + T 0 1 * p.2, T 1 0 * p.1 + T 1 1 * p.2)

/-- `T` preserves `L` iff it maps `(1,1)` into `L`. -/
theorem sl2_mapsTo_L_iff (T : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (∀ p ∈ L, sl2Act T p ∈ L) ↔ Even (T 0 0 + T 0 1 - T 1 0 - T 1 1) := by
  constructor
  · intro h
    have := h (1, 1) (by rw [mem_L]; decide)
    rw [mem_L] at this
    simp only [sl2Act, mul_one] at this
    convert this using 1; ring
  · rintro ⟨k, hk⟩ p hp
    rw [mem_L] at hp ⊢
    obtain ⟨m, hm⟩ := hp
    simp only [sl2Act]
    have hp1 : p.1 = p.2 + (m + m) := by linarith
    rw [hp1]
    exact ⟨k * p.2 + (T 0 0 - T 1 0) * m, by linear_combination p.2 * hk⟩

/-- Counterexample to `core.tex` `prop:basis-inv`: `!![1,1;0,1]` sends `(1,1) ∈ L`
to `(2,1) ∉ L`. -/
theorem sl2_not_mapsTo_L :
    ∃ T : Matrix.SpecialLinearGroup (Fin 2) ℤ, ∃ p ∈ L, sl2Act T p ∉ L :=
  ⟨⟨!![1, 1; 0, 1], by decide⟩, (1, 1), by rw [mem_L]; decide, by
    rw [mem_L]; decide⟩

/-- `x` is an integer. -/
def IsInt (x : ℚ) : Prop := ∃ k : ℤ, x = k

/-- `x` is a half-odd integer, `x ∈ ℤ + ½`. -/
def IsHalfOdd (x : ℚ) : Prop := ∃ k : ℤ, x = k + 1 / 2

theorem IsInt.add {x y : ℚ} : IsInt x → IsInt y → IsInt (x + y) := by
  rintro ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, by push_cast; ring⟩

theorem IsInt.neg {x : ℚ} : IsInt x → IsInt (-x) := by
  rintro ⟨a, rfl⟩; exact ⟨-a, by push_cast; ring⟩

theorem IsInt.sub {x y : ℚ} (hx : IsInt x) (hy : IsInt y) : IsInt (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem isInt_intCast (k : ℤ) : IsInt k := ⟨k, rfl⟩

/-- The group `Λ = {(a,b) ∈ ℚ² | 2a ∈ ℤ, a - b ∈ ℤ} = ℤ² ∪ ((½,½) + ℤ²)`. -/
def Lam : AddSubgroup (ℚ × ℚ) where
  carrier := {p | IsInt (2 * p.1) ∧ IsInt (p.1 - p.2)}
  zero_mem' := ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  add_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨?_, ?_⟩
    · simpa [mul_add] using ha1.add hb1
    · have := ha2.add hb2; simp only [Prod.fst_add, Prod.snd_add]
      convert this using 1; ring
  neg_mem' := by
    rintro a ⟨ha1, ha2⟩
    refine ⟨?_, ?_⟩
    · simpa using ha1.neg
    · have := ha2.neg; simp only [Prod.fst_neg, Prod.snd_neg]
      convert this using 1; ring

theorem mem_Lam {p : ℚ × ℚ} : p ∈ Lam ↔ IsInt (2 * p.1) ∧ IsInt (p.1 - p.2) :=
  Iff.rfl

/-- Boson pairs `L`, embedded in `ℚ²`. -/
def Bos : Set (ℚ × ℚ) := {p | ∃ z ∈ L, p = ((z.1 : ℚ), (z.2 : ℚ))}

/-- Fermion pairs `(ℤ + ½)²` (`core.tex` `ax:lattice`). -/
def Fer : Set (ℚ × ℚ) := {p | IsHalfOdd p.1 ∧ IsHalfOdd p.2}

theorem Bos_subset_Lam : Bos ⊆ (Lam : Set (ℚ × ℚ)) := by
  rintro p ⟨z, -, rfl⟩
  exact ⟨⟨2 * z.1, by push_cast; ring⟩, ⟨z.1 - z.2, by push_cast; ring⟩⟩

theorem Fer_subset_Lam : Fer ⊆ (Lam : Set (ℚ × ℚ)) := by
  rintro p ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  exact ⟨⟨2 * a + 1, by rw [ha]; push_cast; ring⟩, ⟨a - b, by rw [ha, hb]; push_cast; ring⟩⟩

theorem Fer_eq_shift : Fer = {p | ∃ n S : ℤ, p = ((n : ℚ) + 1 / 2, (S : ℚ) + 1 / 2)} := by
  ext p
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; exact ⟨a, b, Prod.ext ha hb⟩
  · rintro ⟨a, b, rfl⟩; exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩

theorem not_isHalfOdd_intCast (k : ℤ) : ¬ IsHalfOdd k := by
  rintro ⟨a, ha⟩
  have h : ((2 * (k - a) : ℤ) : ℚ) = 1 := by push_cast; linarith
  have h' : 2 * (k - a) = 1 := by exact_mod_cast h
  omega

/-- Discrepancy with `core.tex` `ax:hom`: `A_bos ∪ A_fer` is not closed under
addition: `(½,½) + (½,3/2) = (1,2)` is an odd integer pair. -/
theorem bos_union_fer_not_addClosed :
    ¬ ∀ x ∈ Bos ∪ Fer, ∀ y ∈ Bos ∪ Fer, x + y ∈ Bos ∪ Fer := by
  intro h
  have hx : ((1/2 : ℚ), (1/2 : ℚ)) ∈ Bos ∪ Fer := Or.inr ⟨⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
  have hy : ((1/2 : ℚ), (3/2 : ℚ)) ∈ Bos ∪ Fer := Or.inr ⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩⟩
  have hs := h _ hx _ hy
  have e : ((1/2 : ℚ), (1/2 : ℚ)) + ((1/2 : ℚ), (3/2 : ℚ)) = (((1 : ℤ) : ℚ), ((2 : ℤ) : ℚ)) := by
    norm_num
  rw [e] at hs
  rcases hs with ⟨z, hz, hzeq⟩ | ⟨h1, -⟩
  · simp only [Prod.mk.injEq] at hzeq
    have h1 : z.1 = 1 := by exact_mod_cast hzeq.1.symm
    have h2 : z.2 = 2 := by exact_mod_cast hzeq.2.symm
    rw [mem_L, h1, h2] at hz
    exact absurd hz (by decide)
  · exact not_isHalfOdd_intCast 1 h1

end FHQM
