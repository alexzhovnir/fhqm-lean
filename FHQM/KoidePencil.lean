/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.DescartesStar
import FHQM.KoideSpin

/-!
# Lobachevsky, Descartes — and the third: Soddy and the lattice of the Flower of Life

The forms of `KoideHexagon` (three numbers) and `DescartesStar` (four numbers) are members of one
family, and there is exactly one more member with integer jumps. What distinguishes the three is
how two mirrors of the "Vieta jumps" meet: they diverge, they touch, or they cross at `60°`.

**One pencil of forms for three numbers.** `pencil c x y z = x² + y² + z² - c(xy + yz + zx)`.
* `pencil_jump`: the jump `x ↦ c(y + z) - x` preserves it (integral for integer `c`);
* `pencil_Q`: `pencil c = 0 ⇔ Q = c/(c + 2)`: so `c = 1, 2, 4` are `Q = 1/3, 1/2, 2/3`;
* `pencil_four`: `c = 4` is the Koide form (`KoideHexagon`);
* `pencil_two_heron`: `c = 2` is Heron's formula (in physics: the Källén triangle function); it
  vanishes iff one square root is the sum of the other two — three circles tangent to each other
  and to a line (the three-number face of Descartes' theorem);
* `pencil_one`, `pencil_one_zero_iff`: `c = 1` is the squared distance in the hexagonal lattice
  (the lattice of centres of the Flower of Life); it vanishes only when the three numbers are
  equal;
* `equilateral_factor`: over the complex numbers `pencil 1` is the product of the two charged
  combinations `x + ωy + ω²z` and `x + ω²y + ωz` of `KoideTriality`: three complex numbers form an
  equilateral triangle iff `pencil 1 = 0`.

**Two jumps: three types of motion.** `pairJump c` is the product of the jumps of two coordinates.
* `pairJump_trace : tr = c² - 2`, `pairJump_det : det = 1`;
* `pairJump_one_order_three`: `c = 1` — a rotation by `120°` (the mirrors cross at `60°`);
* `pairJump_two_parabolic`: `c = 2` — a limit rotation (the mirrors touch: Descartes);
* `pairJump_four_hyperbolic`: `c = 4` — a shift along a line with factor `(2 + √3)²` (the mirrors
  diverge: Lobachevsky; `unit_sqrt_three` in `KoideHexagon`).

**Three jumps for `c = 1`: the Flower of Life.** `flowerT` is the product of four jumps;
`flowerT_sq`, `flowerT_ne_one`, `flowerT_pow`: it is a translation of infinite order — the three
jumps generate the symmetry group of the hexagonal lattice (reflections in the sides of an
equilateral triangle), while each pair generates the group of the triangle.

**The third member of the family: six numbers.** `sform = 2(Σx)² - 6Σx²` (the cone that makes
`45°` with the diagonal, like `kform` for three numbers and `2·dform` for four).
* `sform_jump₁`, `sform_jump₂`: the jump `a ↦ (b+c+d+e+f) - a`;
* `six_jump_order_three`: two jumps applied three times return every sextuple to itself;
* `sform_soddy`: with one number equal to zero the form is `(Σκ)² - 3Σκ²` — the theorem of
  F. Soddy ("The Kiss Precise", 1936) on five mutually tangent spheres in space;
* `sform_doubled`: on a doubled triple `(a, b, c, a, b, c)` it is `4·kform` — the Koide relation;
* `sform_flower`: in any three of the six numbers its quadratic part is `-4·pencil 1`, the form
  of the hexagonal lattice;
* `sform_integer_points`: `(1,1,1,0,0,0)` and its jump `(1,1,1,3,0,0)` are integer zeros.

**Soddy's spheres.** `soddyForm`, `soddy_jump`;
* `soddy_three_on_table`: three unit balls between two planes, and the ball of radius `1/3` in
  the gap between three unit balls on a table;
* `soddy_koide_table`: a table, two unit balls and two balls of radius `2 - √3` (`table_radius`)
  all touch each other: the curvatures `(0, 1, 2+√3)` are the massless Koide triple
  (`massless_koide_triple`), taken twice.

**The three circles in the triangle.** For numbers with sum `1` (a point of an equilateral
triangle) `Q = Σx²` and the squared distance from the centre is `Q - 1/3` (`ternary_dist`):
the centre is `Q = 1/3`, the inscribed circle is `Q = 1/2`, the circle through the vertices is
`Q = 1`, and the Koide circle `Q = 2/3` lies between them with
`r² = r_in · r_out` (`koide_circle_mean`): the areas are in the ratio `1 : 2 : 4`.
-/

namespace FHQM
open Matrix

/-! ### One pencil of forms -/

/-- `x² + y² + z² - c(xy + yz + zx)`. -/
def pencil (c x y z : ℝ) : ℝ := x ^ 2 + y ^ 2 + z ^ 2 - c * (x * y + y * z + z * x)

/-- The Vieta jump of the first number. -/
theorem pencil_jump (c x y z : ℝ) : pencil c (c * (y + z) - x) y z = pencil c x y z := by
  simp only [pencil]; ring

theorem pencil_symm (c x y z : ℝ) : pencil c x y z = pencil c y z x := by
  simp only [pencil]; ring

/-- The zero set of the pencil is `Q = c/(c + 2)`. -/
theorem pencil_Q (c x y z : ℝ) (hs : x + y + z ≠ 0) (hc : c + 2 ≠ 0) :
    pencil c x y z = 0 ↔ koideQ x y z = c / (c + 2) := by
  unfold koideQ pencil
  rw [div_eq_div_iff (pow_ne_zero 2 hs) hc]
  constructor
  · intro h; linear_combination 2 * h
  · intro h; linear_combination (1 / 2 : ℝ) * h

theorem pencil_four (x y z : ℝ) : pencil 4 x y z = -kform (x, y, z) := by
  simp only [pencil, kform]; ring

/-- `c = 2`: Heron's formula. -/
theorem pencil_two_heron (p q r : ℝ) :
    pencil 2 (p ^ 2) (q ^ 2) (r ^ 2) = -((p + q + r) * (-p + q + r) * (p - q + r) * (p + q - r)) := by
  simp only [pencil]; ring

/-- `c = 1`: the squared distance in the hexagonal lattice. -/
theorem pencil_one (x y z : ℝ) :
    pencil 1 x y z = ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 2 := by
  simp only [pencil]; ring

theorem pencil_one_zero_iff (x y z : ℝ) : pencil 1 x y z = 0 ↔ x = y ∧ y = z := by
  rw [pencil_one]
  constructor
  · intro h
    have h1 : (x - y) ^ 2 = 0 := by nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
    have h2 : (y - z) ^ 2 = 0 := by nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
    exact ⟨by nlinarith [pow_eq_zero_iff (two_ne_zero) |>.mp h1],
      by nlinarith [pow_eq_zero_iff (two_ne_zero) |>.mp h2]⟩
  · rintro ⟨rfl, rfl⟩
    ring

/-- Over the complex numbers the form with `c = 1` is the product of the two charged
combinations: it vanishes iff the three numbers form an equilateral triangle. -/
theorem equilateral_factor (x y z : ℂ) :
    x ^ 2 + y ^ 2 + z ^ 2 - (x * y + y * z + z * x) =
      (x + omega * y + omega ^ 2 * z) * (x + omega ^ 2 * y + omega * z) := by
  linear_combination (-(y ^ 2 + z ^ 2) - y * z * omega) * omega_cube
    - (x * y + x * z + y * z) * omega_sq_add

/-! ### Two jumps: three types of motion -/

/-- The product of the jumps of two coordinates (its linear part). -/
def pairJump (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![c ^ 2 - 1, -c; c, -1]

theorem pairJump_eq (c : ℝ) : pairJump c = !![-1, c; 0, 1] * !![1, 0; c, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pairJump, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem pairJump_trace (c : ℝ) : (pairJump c).trace = c ^ 2 - 2 := by
  simp [pairJump, Matrix.trace_fin_two]; ring

theorem pairJump_det (c : ℝ) : (pairJump c).det = 1 := by
  simp [pairJump, Matrix.det_fin_two]; ring

/-- `c = 1`: a rotation of order three — the mirrors cross at `60°`. -/
theorem pairJump_one_order_three :
    pairJump 1 * pairJump 1 * pairJump 1 = 1 ∧ pairJump 1 ≠ 1 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [pairJump, Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have := congrFun (congrFun h 0) 0
    simp [pairJump] at this

/-- `c = 2`: a limit rotation — the mirrors touch. -/
theorem pairJump_two_parabolic :
    (pairJump 2 - 1) * (pairJump 2 - 1) = 0 ∧ pairJump 2 ≠ 1 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pairJump, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · intro h
    have := congrFun (congrFun h 0) 1
    simp [pairJump] at this

/-- `c = 4`: a shift with the factor `7 + 4√3 = (2 + √3)²` — the mirrors diverge. -/
theorem pairJump_four_hyperbolic :
    pairJump 4 *ᵥ ![2 + √3, 1] = (7 + 4 * √3) • ![2 + √3, 1] := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i
  fin_cases i <;> simp [pairJump, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · linear_combination (-4 : ℝ) * h3
  · ring

/-! ### Three jumps for `c = 1`: the lattice of the Flower of Life -/

/-- The product `S₁ S₂ S₃ S₂` of jumps of three numbers for `c = 1`. -/
def flowerT : Matrix (Fin 3) (Fin 3) ℤ := !![3, -1, -1; 2, 0, -1; 2, -1, 0]

theorem flowerT_eq :
    flowerT = !![-1, 1, 1; 0, 1, 0; 0, 0, 1] * !![1, 0, 0; 1, -1, 1; 0, 0, 1] *
      !![1, 0, 0; 0, 1, 0; 1, 1, -1] * !![1, 0, 0; 1, -1, 1; 0, 0, 1] := by
  decide

/-- It is a translation: `(T - 1)² = 0`. -/
theorem flowerT_sq : (flowerT - 1) * (flowerT - 1) = 0 := by decide

theorem flowerT_ne_one : flowerT ≠ 1 := by decide

/-- Its powers never return to the identity: `Tⁿ = 1 + n(T - 1)`. -/
theorem flowerT_pow (n : ℕ) : flowerT ^ n = 1 + (n : ℤ) • (flowerT - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hN := flowerT_sq
    have hT : flowerT = 1 + (flowerT - 1) := by abel
    calc flowerT ^ (k + 1) = flowerT ^ k * flowerT := pow_succ _ _
      _ = (1 + (k : ℤ) • (flowerT - 1)) * (1 + (flowerT - 1)) := by rw [ih, ← hT]
      _ = 1 + (flowerT - 1) + (k : ℤ) • (flowerT - 1)
            + (k : ℤ) • ((flowerT - 1) * (flowerT - 1)) := by
          rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, smul_mul_assoc]; abel
      _ = 1 + ((k + 1 : ℕ) : ℤ) • (flowerT - 1) := by
          rw [hN, smul_zero, add_zero]; push_cast; rw [add_smul, one_smul]; abel

/-! ### The third member of the family: six numbers -/

/-- `2(Σx)² - 6Σx²` for six numbers. -/
def sform (a b c d e f : ℝ) : ℝ :=
  2 * (a + b + c + d + e + f) ^ 2 - 6 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2)

theorem sform_jump₁ (a b c d e f : ℝ) :
    sform (b + c + d + e + f - a) b c d e f = sform a b c d e f := by
  simp only [sform]; ring

theorem sform_jump₂ (a b c d e f : ℝ) :
    sform a (a + c + d + e + f - b) c d e f = sform a b c d e f := by
  simp only [sform]; ring

/-- The jump of the first number followed by the jump of the second (`s` is the sum of the other
four). -/
def sixStep (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.2 + s - p.1, (p.2 + s - p.1) + s - p.2)

/-- Two jumps applied three times give the identity: a rotation by `120°`. -/
theorem six_jump_order_three (s : ℝ) (p : ℝ × ℝ) : sixStep s (sixStep s (sixStep s p)) = p := by
  refine Prod.ext ?_ ?_ <;> simp only [sixStep] <;> ring

/-- With one number zero: Soddy's relation for five mutually tangent spheres. -/
theorem sform_soddy (a b c d e : ℝ) :
    sform a b c d e 0 = 2 * ((a + b + c + d + e) ^ 2 - 3 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2)) := by
  simp only [sform]; ring

/-- On a doubled triple: the Koide form. -/
theorem sform_doubled (a b c : ℝ) : sform a b c a b c = 4 * kform (a, b, c) := by
  simp only [sform, kform]; ring

/-- In three of the six numbers the quadratic part is the form of the hexagonal lattice. -/
theorem sform_flower (a b c d e f : ℝ) :
    sform a b c d e f = -4 * pencil 1 a b c + 4 * (d + e + f) * (a + b + c)
      + 2 * (d + e + f) ^ 2 - 6 * (d ^ 2 + e ^ 2 + f ^ 2) := by
  simp only [sform, pencil]; ring

theorem sform_integer_points : sform 1 1 1 0 0 0 = 0 ∧ sform 1 1 1 3 0 0 = 0 := by
  constructor <;> simp only [sform] <;> norm_num

/-! ### Soddy's five spheres -/

/-- `(Σκ)² - 3Σκ²` for the curvatures of five spheres. -/
def soddyForm (a b c d e : ℝ) : ℝ :=
  (a + b + c + d + e) ^ 2 - 3 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2)

theorem soddy_jump (a b c d e : ℝ) : soddyForm a b c d (a + b + c + d - e) = soddyForm a b c d e := by
  simp only [soddyForm]; ring

/-- Three unit balls between two parallel planes; three unit balls on a table and the ball of
radius `1/3` in the gap. -/
theorem soddy_three_on_table : soddyForm 1 1 1 0 0 = 0 ∧ soddyForm 1 1 1 0 3 = 0 := by
  constructor <;> simp only [soddyForm] <;> norm_num

/-- A table, two unit balls and two balls of curvature `2 + √3`. -/
theorem soddy_koide_table : soddyForm 0 1 1 (2 + √3) (2 + √3) = 0 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [soddyForm]
  linear_combination (-2 : ℝ) * h3

/-- The radius `r = 2 - √3` of a ball on the table that touches two touching unit balls and its
mirror image: `1 + r² = 4r`. -/
theorem table_radius : (1 : ℝ) + (2 - √3) ^ 2 = 4 * (2 - √3) := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination h3

theorem table_curvature : (2 - √3 : ℝ) * (2 + √3) = 1 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (-1 : ℝ) * h3

/-- The same three numbers are the massless triple of the Koide circle. -/
theorem massless_koide_triple : kform (0, 1, 2 + √3) = 0 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [kform]
  linear_combination (-1 : ℝ) * h3

/-! ### The three circles in the triangle -/

/-- For numbers with sum `1` the squared distance from the centre of the triangle is
`Σx² - 1/3`. -/
theorem ternary_dist (x y z : ℝ) (h : x + y + z = 1) :
    (x - 1 / 3) ^ 2 + (y - 1 / 3) ^ 2 + (z - 1 / 3) ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 - 1 / 3 := by
  linear_combination (-2 / 3 : ℝ) * h

theorem ternary_Q (x y z : ℝ) (h : x + y + z = 1) : koideQ x y z = x ^ 2 + y ^ 2 + z ^ 2 := by
  unfold koideQ; rw [h]; ring

/-- Centre, point of tangency of the inscribed circle, vertex. -/
theorem ternary_points :
    koideQ (1 / 3) (1 / 3) (1 / 3) = 1 / 3 ∧ koideQ (1 / 2) (1 / 2) 0 = 1 / 2 ∧
      koideQ 1 0 0 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold koideQ <;> norm_num

/-- The Koide circle: its squared radius `1/3` is the product of the inscribed radius `√(1/6)`
and the circumscribed radius `√(2/3)`. -/
theorem koide_circle_mean (x y z : ℝ) (h : x + y + z = 1) (hQ : koideQ x y z = 2 / 3) :
    ((x - 1 / 3) ^ 2 + (y - 1 / 3) ^ 2 + (z - 1 / 3) ^ 2) ^ 2 = (1 / 6) * (2 / 3) := by
  rw [ternary_dist x y z h, ← ternary_Q x y z h, hQ]
  norm_num

end FHQM
