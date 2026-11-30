import FHQM.FlowerE8
open FHQM

/-! `E₈` from four copies of the hexagonal lattice and the tetracode. -/

example : ∀ s t : ZMod 3, (s, t) ≠ (0, 0) →
    (Finset.univ.filter fun i => tetra s t i ≠ 0).card = 3 := tetra_weight

/-- info: 'FHQM.tetra_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tetra_weight

example : ∀ s t s' t' : ZMod 3, ∑ i, tetra s t i * tetra s' t' i = 0 := tetra_self_orthogonal

example : ∀ a b : ZMod 3, a ^ 2 - a * b + b ^ 2 = (a + b) ^ 2 := eisenstein_norm_mod_three

example (a b : Fin 4 → ℤ) (s t : ZMod 3)
    (h : ∀ i, ((a i + b i : ℤ) : ZMod 3) = tetra s t i) :
    (3 : ℤ) ∣ ∑ i, (a i ^ 2 - a i * b i + b i ^ 2) := flower_e8_even a b s t h

/-- info: 'FHQM.flower_e8_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms flower_e8_even

example : 4 * 6 + 8 * 3 ^ 3 = 240 := flower_e8_kissing
