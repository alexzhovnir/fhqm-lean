/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.KoideTriality

/-!
# The Koide cone as a hyperbolic plane: the hexagram and the right-angled hexagon

For the square roots `(x, y, z)` of three masses the Koide relation is `kform (x,y,z) = 0`, where
`kform = 4(xy + yz + zx) - (x² + y² + z²) = 2(x+y+z)² - 3(x²+y²+z²)` is a quadratic form of
signature `(1, 2)`. The cone `kform ≥ 0` is therefore a model of the hyperbolic plane (the points
with `kform = 1` form a hyperboloid, the Koide circle is its boundary at infinity), and the
planes `x = 0`, `y = 0`, `z = 0` where a mass vanishes are three of its lines.

**The form.**
* `kform_eq`, `kB_self`: the form and its polar form `kB`;
* `koide_iff_kform_zero`: `Q = 2/3 ⇔ kform = 0`;
* `kform_eisenstein`: `kform = (x+y+z)² - 2·N(x-y, y-z)` with `N(p,q) = p² + pq + q²` the norm of
  the hexagonal (Eisenstein) lattice;
* `kform_no_integer_points`: it has no non-zero integer zero (from `koide_no_integer_points`).

**Six reflections that preserve the form and the integer lattice.**
* `flipE`, `flipM`, `flipT`: change the sign of one root and add four times it to the other two —
  the reflections in the three lines "mass = 0" (`flip_kform`, `flipE_fixed_iff`,
  `flipE_eq_reflection`);
* `jumpE`, `jumpM`, `jumpT`: replace one root `z` by `4(x+y) - z`, the other solution of the Koide
  equation with the same `x`, `y` (`jump_kform`, `vieta_other_root`, `vieta_sum_prod`) — the
  reflections in the three lines `z = 2(x+y)` (`jumpE_fixed_iff`, `jumpE_eq_reflection`);
* `reflections_integral`: all six map integer triples to integer triples.

**They are the sides of a right-angled hexagon.**
* `hexagon_vertices`: the six permutations of `(0, 1, 2)` have `kform = 3` and each is fixed by
  one flip and one jump;
* `flip_jump_comm`: a flip and a jump of two different coordinates commute (two reflections
  commute exactly when their mirrors are perpendicular): all six angles are right;
* `hexagon_gram`: the Gram numbers of the six sides: `cosh = 2` between sides that are next but
  one, `cosh = 3` between opposite sides. (`cosh d = 2` is `d = ln(2 + √3)`; the regular
  right-angled hexagon is the one with side `arccosh 2`.) The dictionary between the Gram
  numbers and hyperbolic distances is standard and is not formalized here.

**The two triangles of the hexagram.**
* `swapC`: the half-turn about the centre `(1,1,1)` (it exchanges the triangle `x, y, z ≥ 0`
  with the inverted triangle); `swapC_kform`, `swapC_flip`: it preserves the form and turns the
  sign flips into the Vieta jumps;
* `hexagram_polar`: the poles of the sides of one triangle are the vertices of the other: the two
  triangles are polar to each other with respect to the Koide circle.

**Units.** Compositions of the reflections stretch special Koide triples by
* `unit_sqrt_three`: `7 + 4√3 = (2 + √3)²`;
* `unit_silver`: `17 + 12√2 = (1 + √2)⁴`;
* `unit_golden`: `φ⁴` — the golden ratio (together with the cyclic permutation `cubeT`);
* `golden_koide_triple`: `(3φ - 1, 11, 26 + 21φ)` is an exact Koide triple with positive roots.

**Chains.** `koide_chain_step`, `chain_charpoly`: a chain in which every three consecutive roots
satisfy the Koide relation obeys `x₊ = 4(b + c) - a`; its characteristic polynomial is
`(λ + 1)(λ² - 5λ + 1)`.

**Distances.** `hexagon_sides_equal`: all six sides have `cosh = 2`;
`kB_reverse_cauchy_schwarz`: inside the cone `kB v w ^ 2 ≥ kform v · kform w` and `kB v w ≥ 0`, so
`cosh d = kB v w / √(kform v · kform w)` defines a distance.

**The cone is self-dual.** `koide_cone_self_dual`: a vector has non-negative scalar product with
every vector of the cone `{Σ ≥ 0, Q ≤ 2/3}` iff it lies in that cone. Together with the positive
octant this is the complete list of self-dual homogeneous cones in dimension three (a known
classification, not formalized).

All of this is a description of the relation `Q = 2/3`; it does not explain it and does not fix
the angle.
-/

namespace FHQM

/-- The Koide form `K = 4(xy + yz + zx) - (x² + y² + z²)`. -/
def kform (v : ℝ × ℝ × ℝ) : ℝ :=
  4 * (v.1 * v.2.1 + v.2.1 * v.2.2 + v.2.2 * v.1) - (v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2)

/-- Its polar form `B(v,w) = 2 (Σv)(Σw) - 3 v·w`. -/
def kB (v w : ℝ × ℝ × ℝ) : ℝ :=
  2 * (v.1 + v.2.1 + v.2.2) * (w.1 + w.2.1 + w.2.2) -
    3 * (v.1 * w.1 + v.2.1 * w.2.1 + v.2.2 * w.2.2)

/-! ### The form -/

theorem kform_eq (x y z : ℝ) :
    kform (x, y, z) = 2 * (x + y + z) ^ 2 - 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  simp only [kform]; ring

theorem kB_self (v : ℝ × ℝ × ℝ) : kB v v = kform v := by
  simp only [kB, kform]; ring

theorem kB_comm (v w : ℝ × ℝ × ℝ) : kB v w = kB w v := by
  simp only [kB]; ring

/-- The Koide relation is the vanishing of the Koide form. -/
theorem koide_iff_kform_zero {x y z : ℝ} (h : x + y + z ≠ 0) :
    koideQ x y z = 2 / 3 ↔ kform (x, y, z) = 0 := by
  have hs : (x + y + z) ^ 2 ≠ 0 := by positivity
  rw [kform_eq, koideQ, div_eq_iff hs]
  constructor <;> intro h' <;> linarith

/-- The form is `(height)² - 2 × (norm of the hexagonal lattice)`. -/
theorem kform_eisenstein (x y z : ℝ) :
    kform (x, y, z) = (x + y + z) ^ 2 - 2 * ((x - y) ^ 2 + (x - y) * (y - z) + (y - z) ^ 2) := by
  simp only [kform]; ring

/-- The form has no non-zero integer zero. -/
theorem kform_no_integer_points (x y z : ℤ) (h : kform ((x : ℝ), (y : ℝ), (z : ℝ)) = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  apply koide_no_integer_points
  rw [kform_eq] at h
  have h' : (3 * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2 + (z : ℝ) ^ 2)) = 2 * ((x : ℝ) + y + z) ^ 2 := by
    linarith
  exact_mod_cast h'

/-! ### Sign flips: reflections in the lines "mass = 0" -/

/-- Change the sign of the first root and add four times it to the other two. -/
def flipE (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (-v.1, v.2.1 + 4 * v.1, v.2.2 + 4 * v.1)

/-- The same for the second root. -/
def flipM (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (v.1 + 4 * v.2.1, -v.2.1, v.2.2 + 4 * v.2.1)

/-- The same for the third root. -/
def flipT (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (v.1 + 4 * v.2.2, v.2.1 + 4 * v.2.2, -v.2.2)

theorem flip_kform (v : ℝ × ℝ × ℝ) :
    kform (flipE v) = kform v ∧ kform (flipM v) = kform v ∧ kform (flipT v) = kform v := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [kform, flipE, flipM, flipT] <;> ring

theorem flip_involutive (v : ℝ × ℝ × ℝ) :
    flipE (flipE v) = v ∧ flipM (flipM v) = v ∧ flipT (flipT v) = v := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [flipE, flipM, flipT]

/-- The fixed points of the flip are the triples with that root equal to zero. -/
theorem flipE_fixed_iff (v : ℝ × ℝ × ℝ) : flipE v = v ↔ v.1 = 0 := by
  obtain ⟨x, y, z⟩ := v
  simp only [flipE, Prod.mk.injEq]
  constructor
  · rintro ⟨h, -, -⟩; linarith
  · intro h; subst h; simp

/-- The flip is the reflection, with respect to the Koide form, in the vector `(-1, 2, 2)`. -/
theorem flipE_eq_reflection (v : ℝ × ℝ × ℝ) :
    flipE v = v - (2 * kB v (-1, 2, 2) / kB (-1, 2, 2) (-1, 2, 2)) • ((-1, 2, 2) : ℝ × ℝ × ℝ) := by
  obtain ⟨x, y, z⟩ := v
  simp only [flipE, kB, Prod.smul_mk, smul_eq_mul, Prod.mk_sub_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-! ### Vieta jumps: reflections in the lines `z = 2(x + y)` -/

/-- Replace the first root by the other solution of the Koide equation. -/
def jumpE (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (4 * (v.2.1 + v.2.2) - v.1, v.2.1, v.2.2)

/-- The same for the second root. -/
def jumpM (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (v.1, 4 * (v.1 + v.2.2) - v.2.1, v.2.2)

/-- The same for the third root. -/
def jumpT (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (v.1, v.2.1, 4 * (v.1 + v.2.1) - v.2.2)

theorem jump_kform (v : ℝ × ℝ × ℝ) :
    kform (jumpE v) = kform v ∧ kform (jumpM v) = kform v ∧ kform (jumpT v) = kform v := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [kform, jumpE, jumpM, jumpT] <;> ring

theorem jump_involutive (v : ℝ × ℝ × ℝ) :
    jumpE (jumpE v) = v ∧ jumpM (jumpM v) = v ∧ jumpT (jumpT v) = v := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [jumpE, jumpM, jumpT]

/-- The fixed points of the jump: the root equals twice the sum of the other two. -/
theorem jumpE_fixed_iff (v : ℝ × ℝ × ℝ) : jumpE v = v ↔ v.1 = 2 * (v.2.1 + v.2.2) := by
  obtain ⟨x, y, z⟩ := v
  simp only [jumpE, Prod.mk.injEq, and_true]
  constructor <;> intro h <;> linarith

/-- The jump is the reflection, with respect to the Koide form, in the vector `(1, 0, 0)`. -/
theorem jumpE_eq_reflection (v : ℝ × ℝ × ℝ) :
    jumpE v = v - (2 * kB v (1, 0, 0) / kB (1, 0, 0) (1, 0, 0)) • ((1, 0, 0) : ℝ × ℝ × ℝ) := by
  obtain ⟨x, y, z⟩ := v
  simp only [jumpE, kB, Prod.smul_mk, smul_eq_mul, Prod.mk_sub_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Given two roots of a Koide triple, the third has a partner: `z' = 4(x + y) - z`. -/
theorem vieta_other_root {x y z : ℝ} (h : kform (x, y, z) = 0) :
    kform (x, y, 4 * (x + y) - z) = 0 := by
  have := (jump_kform (x, y, z)).2.2
  simp only [jumpT] at this
  rw [this, h]

/-- The two partners are the roots of one quadratic equation. -/
theorem vieta_sum_prod {x y z : ℝ} (h : kform (x, y, z) = 0) :
    z + (4 * (x + y) - z) = 4 * (x + y) ∧ z * (4 * (x + y) - z) = x ^ 2 + y ^ 2 - 4 * x * y := by
  simp only [kform] at h
  exact ⟨by ring, by linear_combination h⟩

/-- All six reflections preserve the lattice of integer triples. -/
theorem reflections_integral (a b c : ℤ) :
    flipE ((a : ℝ), (b : ℝ), (c : ℝ)) = (((-a : ℤ) : ℝ), ((b + 4 * a : ℤ) : ℝ), ((c + 4 * a : ℤ) : ℝ)) ∧
    flipM ((a : ℝ), (b : ℝ), (c : ℝ)) = (((a + 4 * b : ℤ) : ℝ), ((-b : ℤ) : ℝ), ((c + 4 * b : ℤ) : ℝ)) ∧
    flipT ((a : ℝ), (b : ℝ), (c : ℝ)) = (((a + 4 * c : ℤ) : ℝ), ((b + 4 * c : ℤ) : ℝ), ((-c : ℤ) : ℝ)) ∧
    jumpE ((a : ℝ), (b : ℝ), (c : ℝ)) = (((4 * (b + c) - a : ℤ) : ℝ), (b : ℝ), (c : ℝ)) ∧
    jumpM ((a : ℝ), (b : ℝ), (c : ℝ)) = ((a : ℝ), ((4 * (a + c) - b : ℤ) : ℝ), (c : ℝ)) ∧
    jumpT ((a : ℝ), (b : ℝ), (c : ℝ)) = ((a : ℝ), (b : ℝ), ((4 * (a + b) - c : ℤ) : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [flipE, flipM, flipT, jumpE, jumpM, jumpT]

/-! ### The right-angled hexagon -/

/-- The six permutations of `(0, 1, 2)` lie on one sheet `kform = 3`; `(0, 1, 2)` is the meeting
point of the sides fixed by `flipE` and `jumpT`. -/
theorem hexagon_vertices :
    kform (0, 1, 2) = 3 ∧ kform (0, 2, 1) = 3 ∧ kform (1, 0, 2) = 3 ∧ kform (2, 0, 1) = 3 ∧
      kform (1, 2, 0) = 3 ∧ kform (2, 1, 0) = 3 ∧
      flipE (0, 1, 2) = (0, 1, 2) ∧ jumpT (0, 1, 2) = (0, 1, 2) ∧
      flipE (0, 2, 1) = (0, 2, 1) ∧ jumpM (0, 2, 1) = (0, 2, 1) := by
  simp only [kform, flipE, jumpT, jumpM]
  norm_num

/-- A flip and a jump of two different coordinates commute: their mirrors are perpendicular. -/
theorem flip_jump_comm (v : ℝ × ℝ × ℝ) :
    flipE (jumpM v) = jumpM (flipE v) ∧ flipE (jumpT v) = jumpT (flipE v) ∧
    flipM (jumpE v) = jumpE (flipM v) ∧ flipM (jumpT v) = jumpT (flipM v) ∧
    flipT (jumpE v) = jumpE (flipT v) ∧ flipT (jumpM v) = jumpM (flipT v) := by
  obtain ⟨x, y, z⟩ := v
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [flipE, flipM, flipT, jumpE, jumpM, jumpT] <;> ring

/-- Gram numbers of the sides. For the mirrors `n`, `m` of two lines that do not meet,
`kB n m ^ 2 = cosh² d · kB n n · kB m m`; perpendicular lines have `kB n m = 0`. -/
theorem hexagon_gram :
    kB (-1, 2, 2) (0, 1, 0) = 0 ∧ kB (-1, 2, 2) (0, 0, 1) = 0 ∧
    kB (-1, 2, 2) (2, -1, 2) ^ 2 = 2 ^ 2 * (kB (-1, 2, 2) (-1, 2, 2) * kB (2, -1, 2) (2, -1, 2)) ∧
    kB (0, 1, 0) (0, 0, 1) ^ 2 = 2 ^ 2 * (kB (0, 1, 0) (0, 1, 0) * kB (0, 0, 1) (0, 0, 1)) ∧
    kB (-1, 2, 2) (1, 0, 0) ^ 2 = 3 ^ 2 * (kB (-1, 2, 2) (-1, 2, 2) * kB (1, 0, 0) (1, 0, 0)) := by
  simp only [kB]
  norm_num

/-! ### The two triangles of the hexagram -/

/-- The half-turn about the centre `(1, 1, 1)`: `v ↦ (2/3)(Σv)(1,1,1) - v`. -/
noncomputable def swapC (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (2 / 3 * (v.1 + v.2.1 + v.2.2) - v.1, 2 / 3 * (v.1 + v.2.1 + v.2.2) - v.2.1,
    2 / 3 * (v.1 + v.2.1 + v.2.2) - v.2.2)

theorem swapC_kform (v : ℝ × ℝ × ℝ) : kform (swapC v) = kform v := by
  simp only [kform, swapC]; ring

theorem swapC_involutive (v : ℝ × ℝ × ℝ) : swapC (swapC v) = v := by
  obtain ⟨x, y, z⟩ := v
  simp only [swapC, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The half-turn exchanges the sign flips with the Vieta jumps. -/
theorem swapC_flip (v : ℝ × ℝ × ℝ) :
    swapC (flipE (swapC v)) = jumpE v ∧ swapC (flipM (swapC v)) = jumpM v ∧
      swapC (flipT (swapC v)) = jumpT v := by
  obtain ⟨x, y, z⟩ := v
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [swapC, flipE, flipM, flipT, jumpE, jumpM, jumpT, Prod.mk.injEq] <;>
    refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The triangle `x, y, z ≥ 0` in the plane `x + y + z = 3` has vertices `(3,0,0)`, `(0,3,0)`,
`(0,0,3)`; the half-turn sends them to `(-1,2,2)`, `(2,-1,2)`, `(2,2,-1)`, which are the mirrors
(poles) of its own sides `x = 0`, `y = 0`, `z = 0`: the two triangles are polar to each other. -/
theorem hexagram_polar :
    swapC (3, 0, 0) = (-1, 2, 2) ∧ swapC (0, 3, 0) = (2, -1, 2) ∧ swapC (0, 0, 3) = (2, 2, -1) ∧
      (∀ v : ℝ × ℝ × ℝ, kB v (-1, 2, 2) = 9 * v.1) ∧ (∀ v : ℝ × ℝ × ℝ, kB v (2, -1, 2) = 9 * v.2.1) ∧
      (∀ v : ℝ × ℝ × ℝ, kB v (2, 2, -1) = 9 * v.2.2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [swapC, Prod.mk.injEq]; norm_num
  · simp only [swapC, Prod.mk.injEq]; norm_num
  · simp only [swapC, Prod.mk.injEq]; norm_num
  · intro v; simp only [kB]; ring
  · intro v; simp only [kB]; ring
  · intro v; simp only [kB]; ring

/-! ### Units: `2 + √3`, the silver ratio and the golden ratio -/

/-- Two sign flips stretch the Koide triple `((1-√3)/4, (1+√3)/4, 1)` by `7 + 4√3 = (2+√3)²`. -/
theorem unit_sqrt_three :
    flipE (flipM ((1 - √3) / 4, (1 + √3) / 4, 1)) =
      (7 + 4 * √3) • (((1 - √3) / 4, (1 + √3) / 4, 1) : ℝ × ℝ × ℝ) ∧
    kform ((1 - √3) / 4, (1 + √3) / 4, 1) = 0 ∧ (2 + √3) ^ 2 = 7 + 4 * √3 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · simp only [flipE, flipM, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination h3
    · linear_combination -h3
    · ring
  · simp only [kform]; linear_combination (-3 / 8 : ℝ) * h3
  · linear_combination h3

/-- A sign flip and the Vieta jump of the same root stretch the Koide triple `(4 - 3√2, 1, 1)` by
`17 + 12√2 = (1 + √2)⁴`. -/
theorem unit_silver :
    flipE (jumpE (4 - 3 * √2, 1, 1)) = (17 + 12 * √2) • ((4 - 3 * √2, 1, 1) : ℝ × ℝ × ℝ) ∧
    kform (4 - 3 * √2, 1, 1) = 0 ∧ (1 + √2) ^ 4 = 17 + 12 * √2 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · simp only [flipE, jumpE, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (36 : ℝ) * h2
    · ring
    · ring
  · simp only [kform]; linear_combination (-9 : ℝ) * h2
  · linear_combination (√2 ^ 2 + 4 * √2 + 8) * h2

/-- Together with the cyclic permutation of the three roots the reflections give the golden
ratio: the Koide triple `(2 - 3φ, 47 - 21φ, 11)` is stretched by `φ⁴`. -/
theorem unit_golden :
    flipE (jumpE (cubeT (2 - 3 * phi, 47 - 21 * phi, 11))) =
      (phi ^ 4) • ((2 - 3 * phi, 47 - 21 * phi, 11) : ℝ × ℝ × ℝ) ∧
    kform (2 - 3 * phi, 47 - 21 * phi, 11) = 0 := by
  have hp := phi_sq
  refine ⟨?_, ?_⟩
  · simp only [flipE, jumpE, cubeT, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (3 * phi ^ 3 + phi ^ 2 + 4 * phi + 5) * hp
    · linear_combination (21 * phi ^ 3 - 26 * phi ^ 2 - 5 * phi - 31) * hp
    · linear_combination (-11 * phi ^ 2 - 11 * phi - 22) * hp
  · simp only [kform]; linear_combination (-198 : ℝ) * hp

/-- An exact Koide triple with positive roots built from the golden ratio. -/
theorem golden_koide_triple :
    kform (3 * phi - 1, 11, 26 + 21 * phi) = 0 ∧ 0 < 3 * phi - 1 ∧
      koideQ (3 * phi - 1) 11 (26 + 21 * phi) = 2 / 3 := by
  have hp := phi_sq
  have h1 := one_lt_phi
  have hk : kform (3 * phi - 1, 11, 26 + 21 * phi) = 0 := by
    simp only [kform]; linear_combination (-198 : ℝ) * hp
  exact ⟨hk, by linarith, (koide_iff_kform_zero (by linarith)).2 hk⟩

/-! ### Chains of Koide triples -/

/-- If `(a, b, c)` is a Koide triple then so is `(b, c, 4(b + c) - a)`. -/
theorem koide_chain_step {a b c : ℝ} (h : kform (a, b, c) = 0) :
    kform (b, c, 4 * (b + c) - a) = 0 := by
  simp only [kform] at h ⊢
  linear_combination h

/-- The characteristic polynomial of the recurrence `x₊ = 4 c + 4 b - a`: the growth factor of a
chain is `(5 + √21)/2`. -/
theorem chain_charpoly (t : ℝ) : t ^ 3 - 4 * t ^ 2 - 4 * t + 1 = (t + 1) * (t ^ 2 - 5 * t + 1) := by
  ring

/-! ### The Koide cone is self-dual -/

/-- The solid Koide cone: `x + y + z ≥ 0` and `Q ≤ 2/3`. -/
def inKoideCone (v : ℝ × ℝ × ℝ) : Prop :=
  0 ≤ v.1 + v.2.1 + v.2.2 ∧ 0 ≤ kform v

/-- The cone is self-dual: `w` has non-negative scalar product with every vector of the cone iff
`w` is in the cone. -/
theorem koide_cone_self_dual (w : ℝ × ℝ × ℝ) :
    (∀ v : ℝ × ℝ × ℝ, inKoideCone v → 0 ≤ v.1 * w.1 + v.2.1 * w.2.1 + v.2.2 * w.2.2) ↔
      inKoideCone w := by
  obtain ⟨u1, u2, u3⟩ := w
  constructor
  · intro h
    have hT : 0 ≤ u1 + u2 + u3 := by
      have := h (1, 1, 1) ⟨by norm_num, by simp only [kform]; norm_num⟩
      simpa using this
    refine ⟨hT, ?_⟩
    by_contra hneg
    have hneg' : kform (u1, u2, u3) < 0 := not_le.mp hneg
    rw [kform_eq] at hneg'
    -- `r² = 3 Σu² - (Σu)² > (Σu)²`
    set T := u1 + u2 + u3 with hTdef
    have hrad : 0 ≤ 3 * (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) - T ^ 2 := by
      nlinarith [sq_nonneg (u1 - u2), sq_nonneg (u2 - u3), sq_nonneg (u1 - u3)]
    set r := √(3 * (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) - T ^ 2) with hrdef
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : r ^ 2 = 3 * (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) - T ^ 2 := Real.sq_sqrt hrad
    have hrT : T < r := by
      by_contra hle
      have hle' : r ≤ T := not_lt.mp hle
      nlinarith [mul_le_mul hle' hle' hr0 hT]
    have key := h (r + T - 3 * u1, r + T - 3 * u2, r + T - 3 * u3)
      ⟨by simp only; nlinarith, by
        simp only [kform]
        nlinarith [hr2]⟩
    simp only at key
    nlinarith [hr2, hrT, hr0, hT]
  · rintro ⟨hT, hK⟩ ⟨x1, x2, x3⟩ ⟨hS, hKx⟩
    simp only at hS hT ⊢
    rw [kform_eq] at hK hKx
    set S := x1 + x2 + x3 with hSdef
    set T := u1 + u2 + u3 with hTdef
    -- cross term of the parts orthogonal to the axis
    set P := (x1 - S / 3) * (u1 - T / 3) + (x2 - S / 3) * (u2 - T / 3) +
      (x3 - S / 3) * (u3 - T / 3) with hP
    have hDx : (x1 - S / 3) ^ 2 + (x2 - S / 3) ^ 2 + (x3 - S / 3) ^ 2 ≤ S ^ 2 / 3 := by
      nlinarith
    have hDu : (u1 - T / 3) ^ 2 + (u2 - T / 3) ^ 2 + (u3 - T / 3) ^ 2 ≤ T ^ 2 / 3 := by
      nlinarith
    have hCS : P ^ 2 ≤ ((x1 - S / 3) ^ 2 + (x2 - S / 3) ^ 2 + (x3 - S / 3) ^ 2) *
        ((u1 - T / 3) ^ 2 + (u2 - T / 3) ^ 2 + (u3 - T / 3) ^ 2) := by
      have hL : ((x1 - S / 3) ^ 2 + (x2 - S / 3) ^ 2 + (x3 - S / 3) ^ 2) *
          ((u1 - T / 3) ^ 2 + (u2 - T / 3) ^ 2 + (u3 - T / 3) ^ 2) - P ^ 2 =
          ((x1 - S / 3) * (u2 - T / 3) - (x2 - S / 3) * (u1 - T / 3)) ^ 2 +
          ((x1 - S / 3) * (u3 - T / 3) - (x3 - S / 3) * (u1 - T / 3)) ^ 2 +
          ((x2 - S / 3) * (u3 - T / 3) - (x3 - S / 3) * (u2 - T / 3)) ^ 2 := by
        rw [hP]; ring
      have hpos : 0 ≤ ((x1 - S / 3) * (u2 - T / 3) - (x2 - S / 3) * (u1 - T / 3)) ^ 2 +
          ((x1 - S / 3) * (u3 - T / 3) - (x3 - S / 3) * (u1 - T / 3)) ^ 2 +
          ((x2 - S / 3) * (u3 - T / 3) - (x3 - S / 3) * (u2 - T / 3)) ^ 2 := by positivity
      linarith
    have hbound : P ^ 2 ≤ (S * T / 3) ^ 2 := by
      have h1 : 0 ≤ (x1 - S / 3) ^ 2 + (x2 - S / 3) ^ 2 + (x3 - S / 3) ^ 2 := by positivity
      have h2 : 0 ≤ (u1 - T / 3) ^ 2 + (u2 - T / 3) ^ 2 + (u3 - T / 3) ^ 2 := by positivity
      calc P ^ 2 ≤ _ := hCS
        _ ≤ (S ^ 2 / 3) * (T ^ 2 / 3) := mul_le_mul hDx hDu h2 (by positivity)
        _ = (S * T / 3) ^ 2 := by ring
    have hST : 0 ≤ S * T / 3 := by positivity
    have hlow := (abs_le_of_sq_le_sq' hbound hST).1
    have hid : x1 * u1 + x2 * u2 + x3 * u3 = S * T / 3 + P := by
      rw [hP, hSdef, hTdef]; ring
    linarith

/-! ### The form really measures distances: the reversed Cauchy–Schwarz inequality -/

/-- All six sides of the hexagon have the same length: for neighbouring vertices `kB = 6` while
`kform = 3`, i.e. `cosh = 2` for every side. -/
theorem hexagon_sides_equal :
    kB (0, 1, 2) (0, 2, 1) = 6 ∧ kB (0, 2, 1) (1, 2, 0) = 6 ∧ kB (1, 2, 0) (2, 1, 0) = 6 ∧
      kB (2, 1, 0) (2, 0, 1) = 6 ∧ kB (2, 0, 1) (1, 0, 2) = 6 ∧ kB (1, 0, 2) (0, 1, 2) = 6 := by
  simp only [kB]
  norm_num

/-- The reversed Cauchy–Schwarz inequality in abstract form: `S`, `T` are the components along
the axis, `Dx`, `Du` the squared lengths across it, `P` the cross term. -/
theorem reverse_cs_core {S T Dx Du P : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T) (hDx : 0 ≤ Dx) (hDu : 0 ≤ Du)
    (hx : 3 * Dx ≤ S ^ 2) (hu : 3 * Du ≤ T ^ 2) (hCS : P ^ 2 ≤ Dx * Du) :
    0 ≤ S * T - 3 * P ∧ (S ^ 2 - 3 * Dx) * (T ^ 2 - 3 * Du) ≤ (S * T - 3 * P) ^ 2 := by
  have hα0 : 0 ≤ √(3 * Dx) := Real.sqrt_nonneg _
  have hβ0 : 0 ≤ √(3 * Du) := Real.sqrt_nonneg _
  have hα2 : √(3 * Dx) ^ 2 = 3 * Dx := Real.sq_sqrt (by positivity)
  have hβ2 : √(3 * Du) ^ 2 = 3 * Du := Real.sq_sqrt (by positivity)
  generalize √(3 * Dx) = α at hα0 hα2
  generalize √(3 * Du) = β at hβ0 hβ2
  have hαS : α ≤ S := (abs_le_of_sq_le_sq' (by rw [hα2]; exact hx) hS).2
  have hβT : β ≤ T := (abs_le_of_sq_le_sq' (by rw [hβ2]; exact hu) hT).2
  have h3P : (3 * P) ^ 2 ≤ (α * β) ^ 2 := by
    have e : (α * β) ^ 2 = 9 * (Dx * Du) := by rw [mul_pow, hα2, hβ2]; ring
    rw [e]; nlinarith
  have hP' := abs_le_of_sq_le_sq' h3P (mul_nonneg hα0 hβ0)
  have h1 : 0 ≤ S * T - α * β := by
    have := mul_le_mul hαS hβT hβ0 hS
    linarith
  have h2 : S * T - α * β ≤ S * T - 3 * P := by linarith [hP'.2]
  refine ⟨by linarith, ?_⟩
  have h3 : (S * T - α * β) ^ 2 ≤ (S * T - 3 * P) ^ 2 := pow_le_pow_left₀ h1 h2 2
  have h4 : (S ^ 2 - 3 * Dx) * (T ^ 2 - 3 * Du) ≤ (S * T - α * β) ^ 2 := by
    rw [← hα2, ← hβ2]
    nlinarith [sq_nonneg (S * β - α * T)]
  linarith

/-- For two vectors of the solid Koide cone the polar form is non-negative and
`kB v w ^ 2 ≥ kform v * kform w`. This is what makes `cosh d = kB v w / √(kform v · kform w)` a
legitimate definition of a distance (the model of the hyperbolic plane). -/
theorem kB_reverse_cauchy_schwarz {v w : ℝ × ℝ × ℝ} (hv : inKoideCone v) (hw : inKoideCone w) :
    0 ≤ kB v w ∧ kform v * kform w ≤ kB v w ^ 2 := by
  obtain ⟨x1, x2, x3⟩ := v
  obtain ⟨u1, u2, u3⟩ := w
  obtain ⟨hS, hKx⟩ := hv
  obtain ⟨hT, hK⟩ := hw
  simp only at hS hT
  rw [kform_eq] at hK hKx
  have key := @reverse_cs_core (x1 + x2 + x3) (u1 + u2 + u3)
    ((x1 - (x1 + x2 + x3) / 3) ^ 2 + (x2 - (x1 + x2 + x3) / 3) ^ 2 + (x3 - (x1 + x2 + x3) / 3) ^ 2)
    ((u1 - (u1 + u2 + u3) / 3) ^ 2 + (u2 - (u1 + u2 + u3) / 3) ^ 2 + (u3 - (u1 + u2 + u3) / 3) ^ 2)
    ((x1 - (x1 + x2 + x3) / 3) * (u1 - (u1 + u2 + u3) / 3) +
      (x2 - (x1 + x2 + x3) / 3) * (u2 - (u1 + u2 + u3) / 3) +
      (x3 - (x1 + x2 + x3) / 3) * (u3 - (u1 + u2 + u3) / 3))
    hS hT (by positivity) (by positivity) (by nlinarith) (by nlinarith) (by
      nlinarith [sq_nonneg ((x1 - (x1 + x2 + x3) / 3) * (u2 - (u1 + u2 + u3) / 3) -
          (x2 - (x1 + x2 + x3) / 3) * (u1 - (u1 + u2 + u3) / 3)),
        sq_nonneg ((x1 - (x1 + x2 + x3) / 3) * (u3 - (u1 + u2 + u3) / 3) -
          (x3 - (x1 + x2 + x3) / 3) * (u1 - (u1 + u2 + u3) / 3)),
        sq_nonneg ((x2 - (x1 + x2 + x3) / 3) * (u3 - (u1 + u2 + u3) / 3) -
          (x3 - (x1 + x2 + x3) / 3) * (u2 - (u1 + u2 + u3) / 3))])
  have ekB : kB (x1, x2, x3) (u1, u2, u3) = (x1 + x2 + x3) * (u1 + u2 + u3) -
      3 * ((x1 - (x1 + x2 + x3) / 3) * (u1 - (u1 + u2 + u3) / 3) +
        (x2 - (x1 + x2 + x3) / 3) * (u2 - (u1 + u2 + u3) / 3) +
        (x3 - (x1 + x2 + x3) / 3) * (u3 - (u1 + u2 + u3) / 3)) := by
    simp only [kB]; ring
  have ekx : kform (x1, x2, x3) = (x1 + x2 + x3) ^ 2 -
      3 * ((x1 - (x1 + x2 + x3) / 3) ^ 2 + (x2 - (x1 + x2 + x3) / 3) ^ 2 +
        (x3 - (x1 + x2 + x3) / 3) ^ 2) := by
    rw [kform_eq]; ring
  have eku : kform (u1, u2, u3) = (u1 + u2 + u3) ^ 2 -
      3 * ((u1 - (u1 + u2 + u3) / 3) ^ 2 + (u2 - (u1 + u2 + u3) / 3) ^ 2 +
        (u3 - (u1 + u2 + u3) / 3) ^ 2) := by
    rw [kform_eq]; ring
  rw [ekB, ekx, eku]
  exact key

end FHQM
