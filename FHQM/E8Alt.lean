/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.E8

/-!
# Alternative functionals on `E₈` (variant (b) of the design)

With `f'(x) = x₁ + x₂`, `g'(x) = x₁ - x₂` (paper indexing):
* `q'(D₈) = L` — the even (boson) class, exactly;
* `q'(E₈ ∖ D₈) = ℤ² ∖ L` — the odd class;
* hence `q'(E₈) = ℤ²` split into the two parity classes: index 2 on all of `E₈`.

This is an isolated mathematical fact for discussion. It does **not** replace the fermion
sector of the theory, which stays `(ℤ + ½)²` (design §4a.3): under `q'` the half-integer part
of `E₈` maps to *odd integer* pairs, not to half-integer ones.
-/

namespace FHQM

/-- `f'(x) = x₁ + x₂`. -/
def f' : (Fin 8 → ℚ) →+ ℚ where
  toFun x := x 0 + x 1
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply]; ring

/-- `g'(x) = x₁ - x₂`. -/
def g' : (Fin 8 → ℚ) →+ ℚ where
  toFun x := x 0 - x 1
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply]; ring

@[simp] theorem f'_apply (x : Fin 8 → ℚ) : f' x = x 0 + x 1 := rfl
@[simp] theorem g'_apply (x : Fin 8 → ℚ) : g' x = x 0 - x 1 := rfl

/-- `q' = (f', g')`. -/
def qAlt (x : Fin 8 → ℚ) : ℚ × ℚ := (f' x, g' x)

/-- Half-odd vector `v + ½` as an element of `ℚ⁸`. -/
def halfVec (v : Fin 8 → ℤ) : Fin 8 → ℚ := fun i => v i + 1 / 2

theorem halfVec_mem_E8 (v : Fin 8 → ℤ) (k : ℤ) (h : ∑ i, v i + 4 = 2 * k) :
    halfVec v ∈ E8 := by
  refine ⟨Or.inr fun i => ⟨v i, rfl⟩, k, ?_⟩
  simp only [halfVec, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have : ((∑ i, v i : ℤ) : ℚ) + 4 = 2 * k := by exact_mod_cast h
  push_cast at this
  linarith

theorem halfVec_not_mem_D8 (v : Fin 8 → ℤ) : halfVec v ∉ D8 := by
  rintro ⟨h, -⟩
  exact not_isInt_and_isHalfOdd (h 0) ⟨v 0, rfl⟩

theorem qAlt_D8 : qAlt '' D8 = Bos := by
  ext p
  constructor
  · rintro ⟨x, ⟨hx, -⟩, rfl⟩
    obtain ⟨a, ha⟩ := hx 0
    obtain ⟨b, hb⟩ := hx 1
    refine ⟨(a + b, a - b), ?_, ?_⟩
    · rw [mem_L]; exact ⟨b, by ring⟩
    · simp [qAlt, ha, hb]
  · rintro ⟨z, hz, rfl⟩
    rw [mem_L] at hz
    obtain ⟨m, hm⟩ := hz
    refine ⟨intVec ![z.2 + m, m, -(z.2 + 2 * m), 0, 0, 0, 0, 0],
      intVec_mem_D8 _ 0 (by simp [Fin.sum_univ_eight]; ring), ?_⟩
    have h1 : z.1 = z.2 + 2 * m := by linarith
    ext <;> simp [qAlt, intVec, h1]; ring

theorem qAlt_halfE8 :
    qAlt '' {x | x ∈ E8 ∧ x ∉ D8} = {p | ∃ z : ℤ × ℤ, z ∉ L ∧ p = ((z.1 : ℚ), (z.2 : ℚ))} := by
  ext p
  constructor
  · rintro ⟨x, ⟨⟨hx | hx, hs⟩, hnd⟩, rfl⟩
    · exact absurd ⟨hx, hs⟩ hnd
    · obtain ⟨a, ha⟩ := hx 0
      obtain ⟨b, hb⟩ := hx 1
      refine ⟨(a + b + 1, a - b), ?_, ?_⟩
      · rw [mem_L]; rintro ⟨c, hc⟩; omega
      · ext <;> simp [qAlt, ha, hb]; ring
  · rintro ⟨z, hz, rfl⟩
    rw [mem_L, Int.not_even_iff_odd] at hz
    obtain ⟨m, hm⟩ := hz
    refine ⟨halfVec ![z.2 + m, m, -(z.2 + 2 * m), 0, 0, 0, 0, 0],
      ⟨halfVec_mem_E8 _ 2 (by simp [Fin.sum_univ_eight]; ring), halfVec_not_mem_D8 _⟩, ?_⟩
    have h1 : z.1 = z.2 + 2 * m + 1 := by linarith
    ext <;> simp [qAlt, halfVec, h1]; ring

theorem qAlt_E8 : qAlt '' E8 = IntPairs := by
  ext p
  constructor
  · rintro ⟨x, ⟨hx | hx, -⟩, rfl⟩
    · exact ⟨(hx 0).add (hx 1), (hx 0).sub (hx 1)⟩
    · refine ⟨(hx 0).add_halfOdd (hx 1), ?_⟩
      obtain ⟨a, ha⟩ := hx 0
      obtain ⟨b, hb⟩ := hx 1
      exact ⟨a - b, by simp only [qAlt, g'_apply, ha, hb]; push_cast; ring⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    by_cases hz : ((a, b) : ℤ × ℤ) ∈ L
    · have hp : p ∈ qAlt '' D8 := by
        rw [qAlt_D8]; exact ⟨(a, b), hz, by ext <;> simp [ha, hb]⟩
      obtain ⟨x, hx, hxp⟩ := hp
      exact ⟨x, D8_le_E8 hx, hxp⟩
    · have hp : p ∈ qAlt '' {x | x ∈ E8 ∧ x ∉ D8} := by
        rw [qAlt_halfE8]; exact ⟨(a, b), hz, by ext <;> simp [ha, hb]⟩
      obtain ⟨x, ⟨hx, -⟩, hxp⟩ := hp
      exact ⟨x, hx, hxp⟩

end FHQM
