import FHQM.Lattice
open FHQM

example : L.index = 2 := L_index
example : ((1:ℤ), (3:ℤ)) ∈ L := by rw [mem_L]; decide
example : ((1:ℤ), (2:ℤ)) ∉ L := by rw [mem_L]; decide
example : ((1/2:ℚ), (3/2:ℚ)) ∈ Lam := by
  rw [mem_Lam]; exact ⟨⟨1, by norm_num⟩, ⟨-1, by norm_num⟩⟩
example : ((1/2:ℚ), (1:ℚ)) ∉ Lam := by
  rw [mem_Lam]; rintro ⟨-, k, hk⟩
  have : (k:ℚ) = -1/2 := by linarith
  have h2 : (2 * k : ℚ) = -1 := by linarith
  exact absurd (by exact_mod_cast h2 : (2 * k : ℤ) = -1) (by omega)
example : ((1/2:ℚ), (3/2:ℚ)) ∈ Fer := ⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩⟩
example (T : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (∀ p ∈ L, sl2Act T p ∈ L) ↔ Even (T 0 0 + T 0 1 - T 1 0 - T 1 1) := sl2_mapsTo_L_iff T
example : ∃ T : Matrix.SpecialLinearGroup (Fin 2) ℤ, ∃ p ∈ L, sl2Act T p ∉ L :=
  sl2_not_mapsTo_L
example : sl2Act ⟨!![1,1;0,1], by decide⟩ (1, 1) = (2, 1) := by decide
example : Bos ⊆ (Lam : Set (ℚ × ℚ)) := Bos_subset_Lam
example : Fer ⊆ (Lam : Set (ℚ × ℚ)) := Fer_subset_Lam
example : ¬ ∀ x ∈ Bos ∪ Fer, ∀ y ∈ Bos ∪ Fer, x + y ∈ Bos ∪ Fer :=
  bos_union_fer_not_addClosed

/-- info: 'FHQM.L_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms L_index
/--
info: 'FHQM.bos_union_fer_not_addClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms bos_union_fer_not_addClosed
/--
info: 'FHQM.sl2_mapsTo_L_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms sl2_mapsTo_L_iff
