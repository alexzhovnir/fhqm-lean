/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.KoideMatrix

/-!
# Koide relation as a product of two overlaps: triangle meets square

A reformulation (elementary trigonometry; no claim of physical origin).

Take a plane with two fixed unit "reference" directions `L`, `R` at angle `δ` to each other,
placed symmetrically at `±δ/2`, and a unit direction `g` at angle `α`. The product of the two
overlaps is `overlap α δ = (g·L)(g·R) = cos(α + δ/2)·cos(α - δ/2) = (cos δ + cos 2α)/2`.

Let three "generation" directions be `60°` apart (`α, α + π/3, α + 2π/3`: the directions of a
hexagon; as lines through the origin they are the three axes of a triangle) and read
`√mₖ = overlap αₖ δ`. Then

* `overlap_koide_iff`: `Q = 2/3 ⇔ cos² δ = 1/2`, i.e. the reference directions are `45°` apart
  (the diagonal of a square) — for every orientation `α`;
* `koide_factorized`: `1 + √2 cos 2α = 2√2 · cos(α + π/8) · cos(α - π/8)`.

In this picture the Koide angle is `θ = 2α`; a mass vanishes when a generation direction becomes
perpendicular to a reference direction, and beyond that point the overlap changes sign — a
natural home for the negative square root in Brannen's neutrino hypothesis
(`θ_ν = 2/9 + π/12`, i.e. `α` shifted by `π/24`).
-/

namespace FHQM

open Real

/-- Product of the overlaps of the direction `α` with two reference directions at `±δ/2`. -/
noncomputable def overlap (α δ : ℝ) : ℝ := cos (α + δ / 2) * cos (α - δ / 2)

theorem overlap_product (α δ : ℝ) :
    cos (α + δ / 2) * cos (α - δ / 2) = (cos δ + cos (2 * α)) / 2 := by
  have hA : cos δ = cos (α + δ / 2) * cos (α - δ / 2) + sin (α + δ / 2) * sin (α - δ / 2) := by
    rw [← cos_sub]; ring_nf
  have hB : cos (2 * α) =
      cos (α + δ / 2) * cos (α - δ / 2) - sin (α + δ / 2) * sin (α - δ / 2) := by
    rw [← cos_add]; ring_nf
  linarith

theorem koide_factorized (α : ℝ) :
    1 + √2 * cos (2 * α) = 2 * √2 * (cos (α + π / 8) * cos (α - π / 8)) := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h := overlap_product α (π / 4)
  rw [show π / 4 / 2 = π / 8 by ring, cos_pi_div_four] at h
  rw [h]
  linear_combination (-1 / 2 : ℝ) * h2

theorem overlap_koide_iff (α δ : ℝ) (h : cos δ ≠ 0) :
    koideQ (overlap α δ) (overlap (α + π / 3) δ) (overlap (α + 2 * π / 3) δ) = 2 / 3 ↔
      cos δ ^ 2 = 1 / 2 := by
  have e0 : overlap α δ = cos δ / 2 + 1 / 2 * cos (2 * α) := by
    rw [overlap, overlap_product]; ring
  have e1 : overlap (α + π / 3) δ = cos δ / 2 + 1 / 2 * cos (2 * α + 2 * π / 3) := by
    rw [overlap, overlap_product]; ring_nf
  have e2 : overlap (α + 2 * π / 3) δ = cos δ / 2 + 1 / 2 * cos (2 * α + 4 * π / 3) := by
    rw [overlap, overlap_product]; ring_nf
  rw [e0, e1, e2, threefold_koide_iff (cos δ / 2) (1 / 2) (2 * α) (by positivity)]
  constructor <;> intro h' <;> linarith

end FHQM
