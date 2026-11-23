/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.Lattice

/-!
# Classification of the mass functional

`core.tex`, axiom `ax:hom` and theorem `th:exp`: a log-additive positive mass functional
on the lattice of quantum numbers has the form `m(n,S) = m₀ · uⁿ · w^S`.

Following design §4a.2, log-additivity is posed on the group `Lam` (bosons and fermions
together), and the exponents are real powers (`Real.rpow`), so half-integer fermion
pairs are covered.
-/

namespace FHQM

/-- **Postulate** (`core.tex` `ax:hom`, restricted to the group `Lam`):
the mass functional is positive and log-additive, `m(x+y)·m(0) = m(x)·m(y)`. -/
structure LogAdditive (m : ℚ × ℚ → ℝ) : Prop where
  pos : ∀ x ∈ Lam, 0 < m x
  add : ∀ x ∈ Lam, ∀ y ∈ Lam, m (x + y) * m 0 = m x * m y

/-- Mass ratio for one step in `n`. -/
noncomputable def nStep (m : ℚ × ℚ → ℝ) : ℝ := m (1, 0) / m 0

/-- Mass ratio for one step in `S`. -/
noncomputable def sStep (m : ℚ × ℚ → ℝ) : ℝ := m (0, 1) / m 0

theorem e1_mem_Lam : ((1 : ℚ), (0 : ℚ)) ∈ Lam := ⟨⟨2, by norm_num⟩, ⟨1, by norm_num⟩⟩

theorem e2_mem_Lam : ((0 : ℚ), (1 : ℚ)) ∈ Lam := ⟨⟨0, by norm_num⟩, ⟨-1, by norm_num⟩⟩

theorem h_mem_Lam : ((1/2 : ℚ), (1/2 : ℚ)) ∈ Lam := ⟨⟨1, by norm_num⟩, ⟨0, by norm_num⟩⟩

namespace LogAdditive

variable {m : ℚ × ℚ → ℝ}

theorem pos0 (h : LogAdditive m) : 0 < m 0 := h.pos 0 Lam.zero_mem

/-- `x ↦ log (m x / m 0)` as an additive map on `Lam`. -/
noncomputable def logHom (h : LogAdditive m) : Lam →+ ℝ where
  toFun x := Real.log (m x / m 0)
  map_zero' := by simp [div_self h.pos0.ne']
  map_add' x y := by
    have hx := h.pos x x.2
    have hy := h.pos y y.2
    have h0 := h.pos0
    rw [← Real.log_mul (div_pos hx h0).ne' (div_pos hy h0).ne']
    congr 1
    have := h.add x x.2 y y.2
    rw [AddSubgroup.coe_add]
    field_simp
    linarith

theorem logHom_apply (h : LogAdditive m) (x : Lam) :
    h.logHom x = Real.log (m x / m 0) := rfl

/-- Linear form of the logarithm on `Lam`. -/
theorem log_linear (h : LogAdditive m) (x : ℚ × ℚ) (hx : x ∈ Lam) :
    Real.log (m x / m 0) =
      (x.1 : ℝ) * Real.log (nStep m) + (x.2 : ℝ) * Real.log (sStep m) := by
  obtain ⟨⟨k, hk⟩, ⟨j, hj⟩⟩ := hx
  set e1 : Lam := ⟨(1, 0), e1_mem_Lam⟩
  set e2 : Lam := ⟨(0, 1), e2_mem_Lam⟩
  set hh : Lam := ⟨(1/2, 1/2), h_mem_Lam⟩
  have hdec : (⟨x, ⟨⟨k, hk⟩, ⟨j, hj⟩⟩⟩ : Lam) = j • e1 + (k - 2 * j) • hh := by
    apply Subtype.ext
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_zsmul, e1, hh]
    ext <;> simp <;> push_cast <;> linarith
  have he2 : e2 = (2 : ℤ) • hh - e1 := by
    apply Subtype.ext
    simp only [AddSubgroup.coe_sub, AddSubgroup.coe_zsmul, e1, e2, hh]
    ext <;> norm_num
  have L1 : Real.log (nStep m) = h.logHom e1 := rfl
  have L2 : Real.log (sStep m) = h.logHom e2 := rfl
  have Lx : Real.log (m x / m 0) = h.logHom ⟨x, ⟨⟨k, hk⟩, ⟨j, hj⟩⟩⟩ := rfl
  rw [Lx, L1, L2, hdec, he2]
  simp only [map_add, map_sub, map_zsmul, zsmul_eq_mul]
  have hk' : (2 : ℝ) * (x.1 : ℝ) = k := by exact_mod_cast hk
  have hj' : (x.1 : ℝ) - (x.2 : ℝ) = j := by exact_mod_cast hj
  push_cast
  linear_combination (-h.logHom hh) * hk' + (2 * h.logHom hh - h.logHom e1) * hj'

theorem nStep_pos (h : LogAdditive m) : 0 < nStep m := div_pos (h.pos _ e1_mem_Lam) h.pos0

theorem sStep_pos (h : LogAdditive m) : 0 < sStep m := div_pos (h.pos _ e2_mem_Lam) h.pos0

/-- `core.tex` `th:exp`: exponential form of the mass functional on `Lam`. -/
theorem exp_form (h : LogAdditive m) :
    ∀ x ∈ Lam, m x = m 0 * nStep m ^ (x.1 : ℝ) * sStep m ^ (x.2 : ℝ) := by
  intro x hx
  have h0 := h.pos0
  have hpos := div_pos (h.pos x hx) h0
  have key := h.log_linear x hx
  rw [Real.rpow_def_of_pos h.nStep_pos, Real.rpow_def_of_pos h.sStep_pos, mul_assoc,
    ← Real.exp_add, mul_comm (Real.log (nStep m)), mul_comm (Real.log (sStep m)), ← key,
    Real.exp_log hpos]
  field_simp

/-- Uniqueness of the constants in `th:exp`. -/
theorem exp_form_unique (_h : LogAdditive m) {m₀ u w : ℝ} (hm₀ : 0 < m₀) (hu : 0 < u)
    (hw : 0 < w) (hrep : ∀ x ∈ Lam, m x = m₀ * u ^ (x.1 : ℝ) * w ^ (x.2 : ℝ)) :
    m₀ = m 0 ∧ u = nStep m ∧ w = sStep m := by
  have h0 : m 0 = m₀ := by simpa using hrep 0 Lam.zero_mem
  have h1 : m (1, 0) = m₀ * u := by simpa using hrep _ e1_mem_Lam
  have h2 : m (0, 1) = m₀ * w := by simpa using hrep _ e2_mem_Lam
  refine ⟨h0.symm, ?_, ?_⟩
  · rw [nStep, h1, h0]; field_simp
  · rw [sStep, h2, h0]; field_simp

/-- Converse of `exp_form`: any `m₀ · u^a · w^b` with positive constants is log-additive. -/
theorem of_rep {m₀ u w : ℝ} (hm₀ : 0 < m₀) (hu : 0 < u) (hw : 0 < w)
    (hrep : ∀ x ∈ Lam, m x = m₀ * u ^ (x.1 : ℝ) * w ^ (x.2 : ℝ)) : LogAdditive m where
  pos x hx := by
    rw [hrep x hx]; positivity
  add x hx y hy := by
    rw [hrep _ (Lam.add_mem hx hy), hrep x hx, hrep y hy, hrep 0 Lam.zero_mem]
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero, Rat.cast_add,
      Rat.cast_zero, Real.rpow_zero, Real.rpow_add hu, Real.rpow_add hw]
    ring

end LogAdditive

end FHQM
