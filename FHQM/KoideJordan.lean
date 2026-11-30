/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.KoidePotential
import FHQM.KoideHexagon

/-!
# Koide's mechanism read algebraically: the vacuum is an idempotent of a spin factor

The space of Hermitian circulants `a·1 + b·P + b̄·P²` is three-dimensional and carries two
different products.

* The matrix product (`circ_mul`). Its idempotents are projectors: every eigenvalue is `0` or
  `1`, so two of the three coincide (`idempotent_spectrum_degenerate`).
* The product in which `P·P` and `P²·P²` are dropped and only `P·P² = 1` is kept. Writing the
  element as `(a, u, v)` with `(u, v)` the two real components of the non-trivial part, this is
  `spinMul`: `(a,u,v)∘(a',u',v') = (aa' + uu' + vv', au' + a'u, av' + a'v)` — the *spin factor*,
  the Jordan algebra of `2 × 2` real symmetric matrices (`spinMat`, `spinMat_jordan`).

For the spin factor:

* `spinMul_comm`, `spinMul_one`, `spinMul_jordan`: it is a commutative unital Jordan algebra;
* `spin_char_eq`: every element satisfies `X∘X = 2a·X - (a² - u² - v²)·1`;
* `spin_idempotent_iff`: `X∘X = X` iff `X = 0`, `X = 1`, or `a = 1/2` and `u² + v² = 1/4`;
* `spin_stationary_iff`: for `(u, v) ≠ 0`, the equation `μ X + κ X∘X = 0` holds iff
  `μ = -2κa` and `a² = u² + v²` — a multiple of a non-trivial idempotent, a null vector;
* `spinMat_det`, `null_iff_outer`: `a² = u² + v²` with `a ≥ 0` iff the matrix
  `[[a+u, v], [v, a-u]]` is `ψψᵀ` for a real two-vector `ψ = (p, q)`.

Link with the masses:

* `koideW_eq_spin`: Koide's `Z₂`-even superpotential is `(3μ/2)·τ(X∘X) + (3κ/2)·τ(X∘X∘X)`, the
  cubic Jordan polynomial of the spin factor (`τ` is the first component; `spin_sq_fst`,
  `spin_cube_fst`);
* `specOf`, `koideF_eq_spin`, `koide_vacuum_iff_spin`: under the linear map from `(a, u, v)` to
  the three eigenvalues, the three vacuum equations of `KoidePotential` are exactly the equation
  `μ X + (3κ/2) X∘X = 0` of the spin factor;
* `kform_specOf`: the Koide form of the spectrum is `9(a² - u² - v²)`;
* `koide_of_two_vector`: for every real two-vector `(p, q) ≠ 0` the three numbers
  `a + 2s`, `a - s ∓ √3 t` with `a = (p²+q²)/2`, `s = (p²-q²)/(2√2)`, `t = pq/√2` satisfy the
  Koide relation.

So in Koide's mechanism the `Z₂` parity replaces the matrix product by the spin-factor product,
and the vacuum equation says that the field is a multiple of an idempotent. In the matrix
algebra this gives two equal masses; in the spin factor it gives a null vector, i.e. the Koide
relation. The spin factor is invariant under all rotations of `(u, v)`, which is why the angle
stays free.
-/

namespace FHQM

/-- The spin-factor product on triples `(a, u, v)`. -/
def spinMul (X Y : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (X.1 * Y.1 + X.2.1 * Y.2.1 + X.2.2 * Y.2.2, X.1 * Y.2.1 + Y.1 * X.2.1,
    X.1 * Y.2.2 + Y.1 * X.2.2)

/-! ### A Jordan algebra -/

theorem spinMul_comm (X Y : ℝ × ℝ × ℝ) : spinMul X Y = spinMul Y X := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [spinMul] <;> ring

theorem spinMul_one (X : ℝ × ℝ × ℝ) : spinMul (1, 0, 0) X = X := by
  obtain ⟨a, u, v⟩ := X
  simp [spinMul]

/-- The Jordan identity `(X∘Y)∘X² = X∘(Y∘X²)`. -/
theorem spinMul_jordan (X Y : ℝ × ℝ × ℝ) :
    spinMul (spinMul X Y) (spinMul X X) = spinMul X (spinMul Y (spinMul X X)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [spinMul] <;> ring

theorem spin_sq_fst (X : ℝ × ℝ × ℝ) :
    (spinMul X X).1 = X.1 ^ 2 + (X.2.1 ^ 2 + X.2.2 ^ 2) := by
  simp only [spinMul]; ring

theorem spin_cube_fst (X : ℝ × ℝ × ℝ) :
    (spinMul (spinMul X X) X).1 = X.1 ^ 3 + 3 * X.1 * (X.2.1 ^ 2 + X.2.2 ^ 2) := by
  simp only [spinMul]; ring

/-- Every element satisfies a quadratic equation; `a² - u² - v²` plays the role of the
determinant. -/
theorem spin_char_eq (X : ℝ × ℝ × ℝ) :
    spinMul X X = (2 * X.1) • X - (X.1 ^ 2 - X.2.1 ^ 2 - X.2.2 ^ 2) • ((1, 0, 0) : ℝ × ℝ × ℝ) := by
  obtain ⟨a, u, v⟩ := X
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [spinMul, Prod.smul_mk, smul_eq_mul, Prod.mk_sub_mk] <;> ring

/-! ### Idempotents and the vacuum equation -/

/-- The idempotents of the spin factor: `0`, `1`, and the null vectors with `a = 1/2`. -/
theorem spin_idempotent_iff (X : ℝ × ℝ × ℝ) :
    spinMul X X = X ↔
      X = (0, 0, 0) ∨ X = (1, 0, 0) ∨ (X.1 = 1 / 2 ∧ X.2.1 ^ 2 + X.2.2 ^ 2 = 1 / 4) := by
  obtain ⟨a, u, v⟩ := X
  simp only [spinMul, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases hu : u = 0
    · by_cases hv : v = 0
      · subst hu hv
        have : a * (a - 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · left; exact ⟨h, rfl, rfl⟩
        · right; left; exact ⟨by linarith, rfl, rfl⟩
      · right; right
        have ha : a = 1 / 2 := by
          have : (2 * a - 1) * v = 0 := by linarith
          have := (mul_eq_zero.mp this).resolve_right hv
          linarith
        subst ha
        exact ⟨rfl, by nlinarith⟩
    · right; right
      have ha : a = 1 / 2 := by
        have : (2 * a - 1) * u = 0 := by linarith
        have := (mul_eq_zero.mp this).resolve_right hu
        linarith
      subst ha
      exact ⟨rfl, by nlinarith⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, h⟩)
    · norm_num
    · norm_num
    · refine ⟨by nlinarith, by ring, by ring⟩

/-- The vacuum equation `μ X + κ X∘X = 0` with a non-zero non-trivial part: the field is a null
vector, `a² = u² + v²`, and its size is fixed by the couplings. -/
theorem spin_stationary_iff {μ κ : ℝ} (hκ : κ ≠ 0) (X : ℝ × ℝ × ℝ)
    (hw : X.2.1 ≠ 0 ∨ X.2.2 ≠ 0) :
    μ • X + κ • spinMul X X = 0 ↔ (μ = -2 * κ * X.1 ∧ X.1 ^ 2 = X.2.1 ^ 2 + X.2.2 ^ 2) := by
  obtain ⟨a, u, v⟩ := X
  simp only [spinMul, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk_eq_zero] at hw ⊢
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hμ : μ + 2 * κ * a = 0 := by
      rcases hw with hu | hv
      · have : (μ + 2 * κ * a) * u = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_right hu
      · have : (μ + 2 * κ * a) * v = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_right hv
    refine ⟨by linarith, ?_⟩
    have : κ * (u ^ 2 + v ^ 2 - a ^ 2) = 0 := by linear_combination h1 - a * hμ
    have := (mul_eq_zero.mp this).resolve_left hκ
    linarith
  · rintro ⟨hμ, hN⟩
    subst hμ
    refine ⟨?_, by ring, by ring⟩
    linear_combination (-κ) * hN

/-! ### The `2 × 2` model: the square of a two-vector -/

/-- The real symmetric matrix `a·1 + u·σ_z + v·σ_x`. -/
def spinMat (X : ℝ × ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![X.1 + X.2.1, X.2.2; X.2.2, X.1 - X.2.1]

/-- `spinMul` is the Jordan product `(MN + NM)/2` of symmetric matrices. -/
theorem spinMat_jordan (X Y : ℝ × ℝ × ℝ) :
    (1 / 2 : ℝ) • (spinMat X * spinMat Y + spinMat Y * spinMat X) = spinMat (spinMul X Y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinMat, spinMul] <;> ring

theorem spinMat_det (X : ℝ × ℝ × ℝ) :
    (spinMat X).det = X.1 ^ 2 - X.2.1 ^ 2 - X.2.2 ^ 2 := by
  simp [spinMat, Matrix.det_fin_two]
  ring

/-- A null vector with `a ≥ 0` is the square of a real two-vector `(p, q)`:
`[[a+u, v], [v, a-u]] = (p, q)ᵀ(p, q)`. -/
theorem null_iff_outer (a u v : ℝ) :
    (0 ≤ a ∧ a ^ 2 = u ^ 2 + v ^ 2) ↔
      ∃ p q : ℝ, a = (p ^ 2 + q ^ 2) / 2 ∧ u = (p ^ 2 - q ^ 2) / 2 ∧ v = p * q := by
  constructor
  · rintro ⟨ha, h⟩
    have h1 : 0 ≤ a + u := by nlinarith [sq_nonneg v, sq_nonneg (a + u), sq_nonneg (a - u)]
    have h2 : 0 ≤ a - u := by nlinarith [sq_nonneg v, sq_nonneg (a + u), sq_nonneg (a - u)]
    have hprod : √(a + u) * √(a - u) = |v| := by
      rw [← Real.sqrt_mul h1, show (a + u) * (a - u) = v ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    have hp := Real.sq_sqrt h1
    have hq := Real.sq_sqrt h2
    rcases le_or_gt 0 v with hv | hv
    · refine ⟨√(a + u), √(a - u), by rw [hp, hq]; ring, by rw [hp, hq]; ring, ?_⟩
      rw [hprod, abs_of_nonneg hv]
    · refine ⟨√(a + u), -√(a - u), by rw [neg_sq, hp, hq]; ring, by rw [neg_sq, hp, hq]; ring, ?_⟩
      rw [mul_neg, hprod, abs_of_neg hv]; ring
  · rintro ⟨p, q, rfl, rfl, rfl⟩
    exact ⟨by positivity, by ring⟩

/-! ### Link with the masses -/

/-- Koide's superpotential is the cubic Jordan polynomial of the spin factor: with `a` the mean
of the three eigenvalues and `N = u² + v²` the squared size of the non-trivial part,
`W = (3μ/2)(a² + N) + (3κ/2)(a³ + 3aN)`. -/
theorem koideW_eq_spin (μ κ x y z : ℝ) :
    koideW μ κ x y z =
      3 * μ / 2 * (((x + y + z) / 3) ^ 2 + ((x ^ 2 + y ^ 2 + z ^ 2) / 3 - ((x + y + z) / 3) ^ 2)) +
        3 * κ / 2 * (((x + y + z) / 3) ^ 3 +
          3 * ((x + y + z) / 3) * ((x ^ 2 + y ^ 2 + z ^ 2) / 3 - ((x + y + z) / 3) ^ 2)) := by
  unfold koideW; ring

/-- The three masses built from one real two-vector always satisfy the Koide relation. -/
theorem koide_of_two_vector (p q : ℝ) (h : p ≠ 0 ∨ q ≠ 0) :
    koideQ ((p ^ 2 + q ^ 2) / 2 + 2 * ((p ^ 2 - q ^ 2) / (2 * √2)))
      ((p ^ 2 + q ^ 2) / 2 - (p ^ 2 - q ^ 2) / (2 * √2) - √3 * (p * q / √2))
      ((p ^ 2 + q ^ 2) / 2 - (p ^ 2 - q ^ 2) / (2 * √2) + √3 * (p * q / √2)) = 2 / 3 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2' : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have ha : (p ^ 2 + q ^ 2) / 2 ≠ 0 := by
    have : 0 < p ^ 2 + q ^ 2 := by
      rcases h with hp | hq
      · have := sq_pos_of_ne_zero hp; positivity
      · have := sq_pos_of_ne_zero hq; positivity
    positivity
  rw [circ_koide_iff _ _ _ ha]
  field_simp
  linear_combination ((p ^ 2 + q ^ 2) ^ 2) * h2

/-! ### The eigenvalue equations are the spin-factor equation -/

/-- From the spin-factor coordinates `(a, u, v)` to the three eigenvalues:
`(a + √2 u, a - u/√2 - √(3/2) v, a - u/√2 + √(3/2) v)`. -/
noncomputable def specOf (X : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (X.1 + √2 * X.2.1, X.1 - √2 / 2 * X.2.1 - √6 / 2 * X.2.2,
    X.1 - √2 / 2 * X.2.1 + √6 / 2 * X.2.2)

/-- The map is injective: the three eigenvalues determine `(a, u, v)`. -/
theorem specOf_eq_zero {X : ℝ × ℝ × ℝ} (h : specOf X = 0) : X = 0 := by
  obtain ⟨a, u, v⟩ := X
  simp only [specOf, Prod.mk_eq_zero] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  have h2' : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h6' : (√6 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have ha : a = 0 := by
    have : 3 * a = 0 := by linear_combination h1 + h2 + h3
    linarith
  subst ha
  have hu : u = 0 := by
    have : √2 * u = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left h2'
  subst hu
  have hv : v = 0 := by
    have : √6 * v = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left h6'
  exact ⟨rfl, rfl, hv⟩

/-- The three partial derivatives of Koide's superpotential at the spectrum of `X` are the three
eigenvalues of `μ X + (3κ/2) X∘X`. -/
theorem koideF_eq_spin (μ κ : ℝ) (X : ℝ × ℝ × ℝ) :
    koideF μ κ (specOf X).1 (specOf X).2.1 (specOf X).2.2 =
        (specOf (μ • X + (3 * κ / 2) • spinMul X X)).1 ∧
    koideF μ κ (specOf X).2.1 (specOf X).1 (specOf X).2.2 =
        (specOf (μ • X + (3 * κ / 2) • spinMul X X)).2.1 ∧
    koideF μ κ (specOf X).2.2 (specOf X).2.1 (specOf X).1 =
        (specOf (μ • X + (3 * κ / 2) • spinMul X X)).2.2 := by
  obtain ⟨a, u, v⟩ := X
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h6 : (√6 : ℝ) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  simp only [koideF, specOf, spinMul, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
  refine ⟨?_, ?_, ?_⟩ <;>
    linear_combination (3 * κ * u ^ 2 / 4) * h2 + (κ * v ^ 2 / 4) * h6

/-- Hence the vacuum equations for the three eigenvalues hold iff `μ X + (3κ/2) X∘X = 0`: the
field is a multiple of an idempotent of the spin factor. -/
theorem koide_vacuum_iff_spin (μ κ : ℝ) (X : ℝ × ℝ × ℝ) :
    (koideF μ κ (specOf X).1 (specOf X).2.1 (specOf X).2.2 = 0 ∧
      koideF μ κ (specOf X).2.1 (specOf X).1 (specOf X).2.2 = 0 ∧
      koideF μ κ (specOf X).2.2 (specOf X).2.1 (specOf X).1 = 0) ↔
      μ • X + (3 * κ / 2) • spinMul X X = 0 := by
  obtain ⟨e1, e2, e3⟩ := koideF_eq_spin μ κ X
  rw [e1, e2, e3]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact specOf_eq_zero (Prod.ext h1 (Prod.ext h2 h3))
  · intro h
    rw [h]
    simp [specOf]

/-- The spectrum of `(a, u, v)` satisfies the Koide relation iff the vector is null. -/
theorem kform_specOf (X : ℝ × ℝ × ℝ) :
    kform (specOf X) = 9 * (X.1 ^ 2 - X.2.1 ^ 2 - X.2.2 ^ 2) := by
  obtain ⟨a, u, v⟩ := X
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h6 : (√6 : ℝ) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  simp only [kform, specOf]
  linear_combination (-9 * u ^ 2 / 2) * h2 + (-3 * v ^ 2 / 2) * h6

/-! ### The matrix product, for comparison -/

open Matrix in
/-- The product of two circulants. The spin-factor product is obtained by dropping the terms
`c c'` and `b b'` (where two rotations compose to a rotation). -/
theorem circ_mul (a b c a' b' c' : ℂ) :
    circ a b c * circ a' b' c' =
      circ (a * a' + b * c' + c * b') (a * b' + b * a' + c * c') (a * c' + c * a' + b * b') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [circ, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- In the matrix algebra an idempotent has all eigenvalues equal to `0` or `1`, so two of the
three coincide. -/
theorem idempotent_spectrum_degenerate {x y z : ℝ} (hx : x ^ 2 = x) (hy : y ^ 2 = y)
    (hz : z ^ 2 = z) : x = y ∨ x = z ∨ y = z := by
  have e (t : ℝ) (ht : t ^ 2 = t) : t = 0 ∨ t = 1 := by
    have : t * (t - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rcases e x hx with rfl | rfl <;> rcases e y hy with rfl | rfl <;> rcases e z hz with rfl | rfl <;>
    simp

end FHQM
