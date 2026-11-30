/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.KoideHexagon

/-!
# The next member of the family: Descartes' circle theorem and the star tetrahedron

The Koide form of three numbers is `2(Σx)² - 3Σx²`. The same expression for `n` numbers,
`2(Σx)² - nΣx²`, describes the cone at 45° to the diagonal `(1,…,1)`. For `n = 4` it is twice
`dform = (a+b+c+d)² - 2(a²+b²+c²+d²)`, and `dform = 0` is the theorem of Descartes for the
curvatures of four mutually tangent circles (`descartes_general` with `g = -1` in `KoideCircles`).

Everything in `KoideHexagon` has its counterpart, one dimension higher, and the figure is the
star tetrahedron.

* `dform_family`: `2·dform = 2(Σk)² - 4Σk²`;
* `dJump1`–`dJump4`: Vieta jumps `a ↦ 2(b+c+d) - a` — the generators of the *Apollonian group*
  that produces Apollonian circle packings (`dform_jump`, `descartes_example`,
  `descartes_soddy`: the inner and outer circles tangent to three unit circles);
* `dFlip1`–`dFlip4`: change the sign of one curvature and add twice it to the others — inversion
  in one of the circles, the generators of the *dual Apollonian group* (`dform_flip`);
* `dFlip_dJump_comm`: a flip and a jump of different circles commute, all twelve pairs — right
  angles again (the relations of the super-Apollonian group of Graham, Lagarias, Mallows, Wilks
  and Yan);
* `octahedron_vertices`: the six permutations of `(2,2,0,0)` are zeros of the form and each lies
  on four of the eight mirrors;
* `descartes_gram`: two mirrors of the same kind are tangent at infinity (`cosh = 1`), opposite
  mirrors have `cosh = 2`.

**The star tetrahedron.** In the hyperplane `a + b + c + d = 4` the region where all four numbers
are non-negative is a regular tetrahedron with vertices `(4,0,0,0)`, …, centre `(1,1,1,1)`.
* `descartes_iff_midsphere`: `dform = 0` iff the point lies on the sphere of radius twice the
  mean around the centre — for mean `1`, radius `2`;
* `star_tetrahedron`: the vertices are at squared distance `12` from the centre and the midpoints
  of the edges at squared distance `4`: the Descartes sphere is the *midsphere*, the sphere
  touching all six edges. The half-turn sends the vertices to `(-2,2,2,2)`, …: the second
  tetrahedron of the star, whose edges cross the edges of the first at the same six points
  (`star_edge_crossing`); these six points are zeros of the form (two parallel lines and two
  equal circles);
* `star_polar`: the vertices of the second tetrahedron are the poles of the faces of the first:
  the two tetrahedra of the star are polar to each other with respect to the Descartes sphere.

So the flips are the reflections in the four faces of one tetrahedron, the jumps in the four
faces of the other, and together they are the eight faces of the octahedron in which the two
tetrahedra intersect. For three numbers the two tetrahedra become the two triangles of the
hexagram and the octahedron becomes the hexagon of `KoideHexagon`.

One difference: `dform` has integer zeros (`descartes_example`; integral Apollonian packings),
the Koide form has none (`kform_no_integer_points`).
-/

namespace FHQM

/-- The Descartes form `(a+b+c+d)² - 2(a²+b²+c²+d²)`. -/
def dform (k : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  (k.1 + k.2.1 + k.2.2.1 + k.2.2.2) ^ 2 -
    2 * (k.1 ^ 2 + k.2.1 ^ 2 + k.2.2.1 ^ 2 + k.2.2.2 ^ 2)

/-- Its polar form. -/
def dB (k l : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  (k.1 + k.2.1 + k.2.2.1 + k.2.2.2) * (l.1 + l.2.1 + l.2.2.1 + l.2.2.2) -
    2 * (k.1 * l.1 + k.2.1 * l.2.1 + k.2.2.1 * l.2.2.1 + k.2.2.2 * l.2.2.2)

theorem dB_self (k : ℝ × ℝ × ℝ × ℝ) : dB k k = dform k := by
  simp only [dB, dform]; ring

/-- The same family as the Koide form: `2(Σ)² - nΣx²` with `n = 4`. -/
theorem dform_family (a b c d : ℝ) :
    2 * dform (a, b, c, d) = 2 * (a + b + c + d) ^ 2 - 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  simp only [dform]; ring

/-! ### Jumps and flips -/

/-- Vieta jump of the first curvature. -/
def dJump1 (k : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (2 * (k.2.1 + k.2.2.1 + k.2.2.2) - k.1, k.2.1, k.2.2.1, k.2.2.2)

/-- Vieta jump of the second curvature. -/
def dJump2 (k : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (k.1, 2 * (k.1 + k.2.2.1 + k.2.2.2) - k.2.1, k.2.2.1, k.2.2.2)

/-- Vieta jump of the third curvature. -/
def dJump3 (k : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (k.1, k.2.1, 2 * (k.1 + k.2.1 + k.2.2.2) - k.2.2.1, k.2.2.2)

/-- Vieta jump of the fourth curvature. -/
def dJump4 (k : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (k.1, k.2.1, k.2.2.1, 2 * (k.1 + k.2.1 + k.2.2.1) - k.2.2.2)

/-- Inversion in the first circle. -/
def dFlip1 (k : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (-k.1, k.2.1 + 2 * k.1, k.2.2.1 + 2 * k.1, k.2.2.2 + 2 * k.1)

/-- Inversion in the second circle. -/
def dFlip2 (k : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (k.1 + 2 * k.2.1, -k.2.1, k.2.2.1 + 2 * k.2.1, k.2.2.2 + 2 * k.2.1)

/-- Inversion in the third circle. -/
def dFlip3 (k : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (k.1 + 2 * k.2.2.1, k.2.1 + 2 * k.2.2.1, -k.2.2.1, k.2.2.2 + 2 * k.2.2.1)

/-- Inversion in the fourth circle. -/
def dFlip4 (k : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (k.1 + 2 * k.2.2.2, k.2.1 + 2 * k.2.2.2, k.2.2.1 + 2 * k.2.2.2, -k.2.2.2)

theorem dform_jump (k : ℝ × ℝ × ℝ × ℝ) :
    dform (dJump1 k) = dform k ∧ dform (dJump2 k) = dform k ∧ dform (dJump3 k) = dform k ∧
      dform (dJump4 k) = dform k := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [dform, dJump1, dJump2, dJump3, dJump4] <;> ring

theorem dform_flip (k : ℝ × ℝ × ℝ × ℝ) :
    dform (dFlip1 k) = dform k ∧ dform (dFlip2 k) = dform k ∧ dform (dFlip3 k) = dform k ∧
      dform (dFlip4 k) = dform k := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [dform, dFlip1, dFlip2, dFlip3, dFlip4] <;> ring

theorem descartes_involutive (k : ℝ × ℝ × ℝ × ℝ) :
    dJump1 (dJump1 k) = k ∧ dJump2 (dJump2 k) = k ∧ dJump3 (dJump3 k) = k ∧
      dJump4 (dJump4 k) = k ∧ dFlip1 (dFlip1 k) = k ∧ dFlip2 (dFlip2 k) = k ∧
      dFlip3 (dFlip3 k) = k ∧ dFlip4 (dFlip4 k) = k := by
  obtain ⟨a, b, c, d⟩ := k
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    simp only [dJump1, dJump2, dJump3, dJump4, dFlip1, dFlip2, dFlip3, dFlip4] <;> ring

/-- An inversion and a Vieta jump of different circles commute: all twelve pairs. Each of the
eight mirrors is perpendicular to three mirrors of the other kind — the faces of an octahedron. -/
theorem dFlip_dJump_comm (k : ℝ × ℝ × ℝ × ℝ) :
    dFlip1 (dJump2 k) = dJump2 (dFlip1 k) ∧ dFlip1 (dJump3 k) = dJump3 (dFlip1 k) ∧
    dFlip1 (dJump4 k) = dJump4 (dFlip1 k) ∧ dFlip2 (dJump1 k) = dJump1 (dFlip2 k) ∧
    dFlip2 (dJump3 k) = dJump3 (dFlip2 k) ∧ dFlip2 (dJump4 k) = dJump4 (dFlip2 k) ∧
    dFlip3 (dJump1 k) = dJump1 (dFlip3 k) ∧ dFlip3 (dJump2 k) = dJump2 (dFlip3 k) ∧
    dFlip3 (dJump4 k) = dJump4 (dFlip3 k) ∧ dFlip4 (dJump1 k) = dJump1 (dFlip4 k) ∧
    dFlip4 (dJump2 k) = dJump2 (dFlip4 k) ∧ dFlip4 (dJump3 k) = dJump3 (dFlip4 k) := by
  obtain ⟨a, b, c, d⟩ := k
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    simp only [dJump1, dJump2, dJump3, dJump4, dFlip1, dFlip2, dFlip3, dFlip4] <;> ring

/-- Gram numbers: two jumps (or two flips) have `cosh² = 1`, a flip and the jump of the same
circle `cosh² = 4`, a flip and a jump of different circles are perpendicular. -/
theorem descartes_gram :
    dB (1, 0, 0, 0) (0, 1, 0, 0) ^ 2 = dB (1, 0, 0, 0) (1, 0, 0, 0) * dB (0, 1, 0, 0) (0, 1, 0, 0) ∧
    dB (-2, 2, 2, 2) (2, -2, 2, 2) ^ 2 =
      dB (-2, 2, 2, 2) (-2, 2, 2, 2) * dB (2, -2, 2, 2) (2, -2, 2, 2) ∧
    dB (-2, 2, 2, 2) (1, 0, 0, 0) ^ 2 =
      2 ^ 2 * (dB (-2, 2, 2, 2) (-2, 2, 2, 2) * dB (1, 0, 0, 0) (1, 0, 0, 0)) ∧
    dB (-2, 2, 2, 2) (0, 1, 0, 0) = 0 := by
  simp only [dB]
  norm_num

/-- An integer zero: the curvatures `(-1, 2, 2, 3)` of an integral Apollonian packing; the jump
of the first curvature gives `(15, 2, 2, 3)`. -/
theorem descartes_example :
    dform (-1, 2, 2, 3) = 0 ∧ dJump1 (-1, 2, 2, 3) = (15, 2, 2, 3) ∧ dform (15, 2, 2, 3) = 0 := by
  simp only [dform, dJump1]
  norm_num

/-- Three mutually tangent unit circles: the inner and the outer circle touching all three have
curvatures `3 + 2√3` and `3 - 2√3`, and the Vieta jump takes one to the other. -/
theorem descartes_soddy :
    dform (1, 1, 1, 3 + 2 * √3) = 0 ∧ dJump4 (1, 1, 1, 3 + 2 * √3) = (1, 1, 1, 3 - 2 * √3) ∧
      dform (1, 1, 1, 3 - 2 * √3) = 0 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · simp only [dform]; linear_combination (-4 : ℝ) * h3
  · simp only [dJump4, Prod.mk.injEq, true_and]; ring
  · simp only [dform]; linear_combination (-4 : ℝ) * h3

/-- The six vertices of the octahedron — the permutations of `(2, 2, 0, 0)`, where an edge of one
tetrahedron crosses an edge of the other — are zeros of the form, and each lies on four of the
eight mirrors (two inversions and two jumps). -/
theorem octahedron_vertices :
    dform (2, 2, 0, 0) = 0 ∧ dform (2, 0, 2, 0) = 0 ∧ dform (2, 0, 0, 2) = 0 ∧
    dform (0, 2, 2, 0) = 0 ∧ dform (0, 2, 0, 2) = 0 ∧ dform (0, 0, 2, 2) = 0 ∧
    dFlip3 (2, 2, 0, 0) = (2, 2, 0, 0) ∧ dFlip4 (2, 2, 0, 0) = (2, 2, 0, 0) ∧
    dJump1 (2, 2, 0, 0) = (2, 2, 0, 0) ∧ dJump2 (2, 2, 0, 0) = (2, 2, 0, 0) := by
  simp only [dform, dFlip3, dFlip4, dJump1, dJump2]
  norm_num

/-! ### The star tetrahedron -/

/-- Descartes' relation says that the point lies on the sphere of radius `2 × mean` around
`(mean, mean, mean, mean)`. -/
theorem descartes_iff_midsphere (a b c d : ℝ) :
    dform (a, b, c, d) = 0 ↔
      (a - (a + b + c + d) / 4) ^ 2 + (b - (a + b + c + d) / 4) ^ 2 +
        (c - (a + b + c + d) / 4) ^ 2 + (d - (a + b + c + d) / 4) ^ 2 =
        (2 * ((a + b + c + d) / 4)) ^ 2 := by
  simp only [dform]
  constructor <;> intro h <;> linarith

/-- In the hyperplane of sum `4`: vertices of the tetrahedron at squared distance `12` from the
centre `(1,1,1,1)`, midpoints of its edges at squared distance `4` — on the Descartes sphere. -/
theorem star_tetrahedron :
    ((4 : ℝ) - 1) ^ 2 + (0 - 1) ^ 2 + (0 - 1) ^ 2 + (0 - 1) ^ 2 = 12 ∧
    ((2 : ℝ) - 1) ^ 2 + (2 - 1) ^ 2 + (0 - 1) ^ 2 + (0 - 1) ^ 2 = 4 ∧
    dform (2, 2, 0, 0) = 0 ∧ dform (4, 0, 0, 0) = -16 := by
  simp only [dform]
  norm_num

/-- The half-turn about the centre: `k ↦ (1/2)(Σk)(1,1,1,1) - k`. -/
noncomputable def dSwap (k : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  ((k.1 + k.2.1 + k.2.2.1 + k.2.2.2) / 2 - k.1, (k.1 + k.2.1 + k.2.2.1 + k.2.2.2) / 2 - k.2.1,
    (k.1 + k.2.1 + k.2.2.1 + k.2.2.2) / 2 - k.2.2.1,
    (k.1 + k.2.1 + k.2.2.1 + k.2.2.2) / 2 - k.2.2.2)

theorem dSwap_dform (k : ℝ × ℝ × ℝ × ℝ) : dform (dSwap k) = dform k := by
  simp only [dform, dSwap]; ring

/-- The half-turn exchanges inversions and Vieta jumps. -/
theorem dSwap_flip (k : ℝ × ℝ × ℝ × ℝ) :
    dSwap (dFlip1 (dSwap k)) = dJump1 k ∧ dSwap (dFlip2 (dSwap k)) = dJump2 k ∧
      dSwap (dFlip3 (dSwap k)) = dJump3 k ∧ dSwap (dFlip4 (dSwap k)) = dJump4 k := by
  obtain ⟨a, b, c, d⟩ := k
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    simp only [dSwap, dFlip1, dFlip2, dFlip3, dFlip4, dJump1, dJump2, dJump3, dJump4] <;> ring

/-- The second tetrahedron of the star: the half-turn images of the vertices. An edge of the
first tetrahedron and an edge of the second cross at `(2, 2, 0, 0)`. -/
theorem star_edge_crossing :
    dSwap (4, 0, 0, 0) = (-2, 2, 2, 2) ∧ dSwap (0, 4, 0, 0) = (2, -2, 2, 2) ∧
    dSwap (0, 0, 4, 0) = (2, 2, -2, 2) ∧ dSwap (0, 0, 0, 4) = (2, 2, 2, -2) ∧
    ((4 : ℝ) + 0) / 2 = 2 ∧ ((0 : ℝ) + 4) / 2 = 2 ∧ ((-2 : ℝ) + 2) / 2 = 0 ∧
    ((2 : ℝ) + -2) / 2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | (simp only [dSwap, Prod.mk.injEq]; norm_num)
      | norm_num

/-- The vertices of the second tetrahedron are the poles of the four faces of the first. -/
theorem star_polar (k : ℝ × ℝ × ℝ × ℝ) :
    dB k (-2, 2, 2, 2) = 8 * k.1 ∧ dB k (2, -2, 2, 2) = 8 * k.2.1 ∧
      dB k (2, 2, -2, 2) = 8 * k.2.2.1 ∧ dB k (2, 2, 2, -2) = 8 * k.2.2.2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [dB] <;> ring

end FHQM
