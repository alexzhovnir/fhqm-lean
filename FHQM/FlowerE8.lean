/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.KoidePencil

/-!
# `E₈` from four copies of the lattice of the Flower of Life

The densest packing of circles in the plane is the hexagonal one (the pattern of the Flower of
Life): six circles around each circle. M. Viazovska proved in 2016 that in dimension `8` the
densest packing of balls is the lattice `E₈` (240 balls around each ball), and with H. Cohn,
A. Kumar, S. Miller and D. Radchenko that in dimension `24` it is the Leech lattice. (Both proofs
were checked in Lean in 2026 by the "Sphere Packing in Lean" project and Math, Inc.)

There is a direct bridge from the plane to dimension `8`, known from the book of Conway and
Sloane: the hexagonal lattice is the ring of Eisenstein integers `a + bω`; take four of them and
keep the quadruples whose residues modulo `√-3` form a word of the *tetracode*, a code of nine
words over the field of three elements. The result is `E₈` (with the norm scaled by `2/3`).

This file proves the algebraic ingredients of that construction:
* `tetra s t = (s, s+t, s+2t, t)`: the nine words; `tetra_weight`: every non-zero word has
  exactly three non-zero letters; `tetra_self_orthogonal`: any two words are orthogonal;
* `eisenstein_norm_mod_three`: the norm `a² - ab + b²` of `a + bω` is the square of its residue
  `a + b` modulo `3`;
* `flower_e8_even`: for a quadruple of Eisenstein integers whose residues form a word of the
  tetracode the sum of the four norms is divisible by `3` — after the scaling by `2/3` every
  vector has even norm;
* `flower_e8_kissing`: the shortest vectors: `4·6` of the form `(√-3·unit, 0, 0, 0)` and
  `8·3³` lifts of the eight non-zero words, `240` in total.

Checked numerically, not in Lean (`scripts/flower_e8.py`): the lattice so defined has
`240, 2160, 6720` vectors of the first three norms (the coefficients of the theta series of
`E₈`) and determinant `1`; an even unimodular lattice of rank `8` is `E₈`.

No physical statement is made here. The link to the rest of the repository is the common
ingredient: the hexagonal lattice, the cube root of unity `ω` and the field of three elements.
-/

namespace FHQM

/-- The tetracode: the nine words `(s, s+t, s+2t, t)` over the field of three elements. -/
def tetra (s t : ZMod 3) : Fin 4 → ZMod 3 := ![s, s + t, s + 2 * t, t]

/-- Every non-zero word has exactly three non-zero letters. -/
theorem tetra_weight : ∀ s t : ZMod 3, (s, t) ≠ (0, 0) →
    (Finset.univ.filter fun i => tetra s t i ≠ 0).card = 3 := by decide

/-- Any two words are orthogonal (the code is self-dual). -/
theorem tetra_self_orthogonal : ∀ s t s' t' : ZMod 3,
    ∑ i, tetra s t i * tetra s' t' i = 0 := by decide

/-- Modulo `3` the norm of an Eisenstein integer is the square of its residue. -/
theorem eisenstein_norm_mod_three : ∀ a b : ZMod 3, a ^ 2 - a * b + b ^ 2 = (a + b) ^ 2 := by
  decide

/-- Evenness: the sum of the norms of a lift of a code word is divisible by `3`. -/
theorem flower_e8_even (a b : Fin 4 → ℤ) (s t : ZMod 3)
    (h : ∀ i, ((a i + b i : ℤ) : ZMod 3) = tetra s t i) :
    (3 : ℤ) ∣ ∑ i, (a i ^ 2 - a i * b i + b i ^ 2) := by
  have key : ((∑ i, (a i ^ 2 - a i * b i + b i ^ 2) : ℤ) : ZMod 3) = 0 := by
    push_cast
    have hterm : ∀ i, ((a i : ZMod 3)) ^ 2 - (a i : ZMod 3) * (b i : ZMod 3) + (b i : ZMod 3) ^ 2
        = tetra s t i * tetra s t i := by
      intro i
      rw [eisenstein_norm_mod_three, ← h i]
      push_cast
      ring
    rw [Finset.sum_congr rfl fun i _ => hterm i]
    exact tetra_self_orthogonal s t s t
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp key

/-- The number of shortest vectors. -/
theorem flower_e8_kissing : 4 * 6 + 8 * 3 ^ 3 = 240 := by norm_num

end FHQM
