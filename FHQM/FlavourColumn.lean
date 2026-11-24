/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.FlavourAxes

/-!
# Why a residual symmetry fixes a column of the mixing matrix

`FlavourAxes` computed angles between symmetry axes and used the identification "electron
component of the fixed column = cosine of the angle between the axes".  Here is the reason.

* `fixed_axis_of_commute`: if a map `M` commutes with a symmetry `S`, then `M` sends every fixed
  point of `S` to a fixed point of `S`.  When the fixed points of `S` form a line, that line is
  therefore mapped into itself: its direction is an eigenvector of every (linear) `M` commuting
  with `S`.
* The fixed points of the rotations of `FlavourAxes` are lines: `cubeS_fixed`, `cubeU_fixed`,
  `cubeT_fixed`, `icoR_fixed`, `icoSy_fixed`.
* Consequences `cube_charged_axis`, `cube_neutrino_axis`, `ico_charged_axis`, `ico_neutrino_axis`:
  a charged-lepton mass matrix invariant under the three-fold (five-fold) rotation has the axis
  `(1,1,1)` (`(0,1,φ)`) as an eigenvector, and a neutrino mass matrix invariant under a two-fold
  rotation has that rotation's axis as an eigenvector.

Labelling the charged-lepton eigenvector on the axis as the electron and the neutrino eigenvector
on the two-fold axis as the `i`-th mass state, the mixing element `U_{ei}` is the scalar product of
the two unit axes, which is the cosine evaluated in `FlavourAxes`.  (The labelling is a choice of
the model; the other eigenvectors and the remaining free rotation are not fixed by the symmetry.)
-/

namespace FHQM

/-- A map commuting with `S` preserves the fixed-point set of `S`. -/
theorem fixed_axis_of_commute {V : Type*} (S M : V → V) (a : V) (ha : S a = a)
    (hc : ∀ v, S (M v) = M (S v)) : S (M a) = M a := by rw [hc, ha]

/-- Two-fold rotation of the icosahedron about `(0,1,0)`. -/
def icoSy (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (-v.1, v.2.1, -v.2.2)

theorem icoSy_order (v : ℝ × ℝ × ℝ) : icoSy (icoSy v) = v := by simp [icoSy]

/-- `icoSy` permutes the icosahedron vertices, e.g. `(0,1,φ) ↦ (0,1,-φ)`, `(1,φ,0) ↦ (-1,φ,0)`. -/
theorem icoSy_vertices : icoSy (0, 1, phi) = (0, 1, -phi) ∧ icoSy (1, phi, 0) = (-1, phi, 0) := by
  simp [icoSy]

theorem cubeS_fixed {v : ℝ × ℝ × ℝ} (h : cubeS v = v) : v = (v.1, 0, 0) := by
  obtain ⟨x, y, z⟩ := v
  simp only [cubeS, Prod.mk.injEq] at h ⊢
  exact ⟨trivial, by linarith [h.2.1], by linarith [h.2.2]⟩

theorem cubeU_fixed {v : ℝ × ℝ × ℝ} (h : cubeU v = v) : v = (0, v.2.1, v.2.1) := by
  obtain ⟨x, y, z⟩ := v
  simp only [cubeU, Prod.mk.injEq] at h ⊢
  exact ⟨by linarith [h.1], trivial, by linarith [h.2.1]⟩

theorem cubeT_fixed {v : ℝ × ℝ × ℝ} (h : cubeT v = v) : v = (v.1, v.1, v.1) := by
  obtain ⟨x, y, z⟩ := v
  simp only [cubeT, Prod.mk.injEq] at h ⊢
  exact ⟨trivial, by linarith [h.1], by linarith [h.1, h.2.1]⟩

theorem icoSy_fixed {v : ℝ × ℝ × ℝ} (h : icoSy v = v) : v = (0, v.2.1, 0) := by
  obtain ⟨x, y, z⟩ := v
  simp only [icoSy, Prod.mk.injEq] at h ⊢
  exact ⟨by linarith [h.1], trivial, by linarith [h.2.2]⟩

/-- The fixed points of the five-fold rotation form the line through `(0, 1, φ)`. -/
theorem icoR_fixed {v : ℝ × ℝ × ℝ} (h : icoR v = v) : v = (0, v.2.1, v.2.1 * phi) := by
  obtain ⟨x, y, z⟩ := v
  simp only [icoR, Prod.mk.injEq] at h ⊢
  obtain ⟨h1, h2, -⟩ := h
  have hx : (4 * phi - 4) * x = 0 := by
    linear_combination 2 * h2 - 2 * (phi - 1) * h1 + (x - y) * phi_sq
  have hphi : (4 * phi - 4) ≠ 0 := by have := one_lt_phi; linarith
  have x0 : x = 0 := by rcases mul_eq_zero.1 hx with h | h; exact absurd h hphi; exact h
  subst x0
  refine ⟨rfl, ?_, ?_⟩ <;> first | trivial | rfl | linarith [h1]

/-- Charged leptons, cube: any map commuting with the three-fold rotation keeps the axis. -/
theorem cube_charged_axis (M : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (hc : ∀ v, cubeT (M v) = M (cubeT v)) :
    M (1, 1, 1) = ((M (1, 1, 1)).1, (M (1, 1, 1)).1, (M (1, 1, 1)).1) :=
  cubeT_fixed (fixed_axis_of_commute cubeT M _ cubeT_axis hc)

/-- Neutrinos, cube: any map commuting with a two-fold rotation keeps its axis (TM2 and TM1). -/
theorem cube_neutrino_axis (M : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) :
    ((∀ v, cubeS (M v) = M (cubeS v)) → M (1, 0, 0) = ((M (1, 0, 0)).1, 0, 0)) ∧
    ((∀ v, cubeU (M v) = M (cubeU v)) → M (0, 1, 1) = (0, (M (0, 1, 1)).2.1, (M (0, 1, 1)).2.1)) :=
  ⟨fun hc => cubeS_fixed (fixed_axis_of_commute cubeS M _ cubeS_axis hc),
   fun hc => cubeU_fixed (fixed_axis_of_commute cubeU M _ cubeU_axis hc)⟩

/-- Charged leptons, icosahedron: any map commuting with the five-fold rotation keeps the axis. -/
theorem ico_charged_axis (M : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (hc : ∀ v, icoR (M v) = M (icoR v)) :
    M (0, 1, phi) = (0, (M (0, 1, phi)).2.1, (M (0, 1, phi)).2.1 * phi) :=
  icoR_fixed (fixed_axis_of_commute icoR M _ icoR_axis hc)

/-- Neutrinos, icosahedron: any map commuting with the two-fold rotation keeps its axis. -/
theorem ico_neutrino_axis (M : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (hc : ∀ v, icoSy (M v) = M (icoSy v)) :
    M (0, 1, 0) = (0, (M (0, 1, 0)).2.1, 0) :=
  icoSy_fixed (fixed_axis_of_commute icoSy M _ (by simp [icoSy]) hc)

end FHQM
