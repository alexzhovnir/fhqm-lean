/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.KoideDesign

/-!
# Where the Koide condition can come from: Koide's superpotential, checked with controls

`KoideTriality` shows that the three-fold symmetry gives the form of the spectrum but not the
condition `a² = 2(s² + t²)`. A mechanism for this condition was proposed by Y. Koide
(arXiv:0705.2275, eqs. (2.3)–(2.10); the earlier non-supersymmetric version is reviewed in
hep-ph/0506247). It is formalized here for the three eigenvalues `x, y, z` of the field (for an
invariant function of a `3 × 3` matrix this loses nothing: at a diagonal point the gradient is
diagonal). Write `s = x + y + z`, `q = x² + y² + z²`; the Koide relation is `q = (2/3) s²`.

**The mechanism.** `koideW μ κ = (μ/2) q + (κ/2)(s q - (2/9) s³)` is `(μ/2) tr φ² + (κ/2)·tr φ³`
with the cube of the traceless part removed (this is what Koide's `Z₂` parity does).
* `koideW_hasDerivAt` (and `₂`, `₃`): its partial derivatives are `koideF`;
* `koide_of_superpotential`, `koide_of_superpotential_Q`: at a stationary point with two
  different eigenvalues, `μ = -κ s` and `q = (2/3) s²` — the Koide relation.

**The angle is not fixed by it.**
* `koide_superpotential_flat`: every point with `s = -μ/κ` on the Koide cone is stationary;
* `koide_superpotential_circle`: in particular the whole Brannen circle
  `M (1 + √2 cos(θ + 2πk/3))`, for every `θ`.

**Controls: what happens without the assumptions.**
* `koideT3_hasDerivAt`, `flux_term_forces_degeneracy`: if the removed term
  `T₃ = Σ (vᵢ - s/3)³` — the only cubic invariant that depends on the angle (`∝ cos 3δ`) — is put
  back with any non-zero coefficient, every stationary point has two equal eigenvalues;
* `general_even_stationary`, `general_even_Q`: without that term but with general couplings,
  `W = A s² + B q + C s³ + D s q`, a stationary point has `Q = 2A/B - 3C/D`. The value `2/3`
  appears only for the particular coefficients of `koideW` (`koideF_eq_genF`); e.g. an extra
  `(tr φ)²` term shifts it (`extra_trace_term_shifts_Q`).

**The non-supersymmetric version** (hep-ph/0506247): `V = m R + (λ/2) R² + η σ² D` with
`R = σ² + π² + η²`, `D = π² + η²`.
* `koide_of_potential`: a stationary point with `σ ≠ 0`, `D ≠ 0` has `D = σ²`;
* `quartic_exchange_symmetric`, `quartic_counterexample`: this works because the potential is
  symmetric under `σ² ↔ D`; a general potential with the same symmetry group does not give it;
* `doublet_sq`, `singlet_sq`, `koide_iff_doublet_eq_singlet`: `D = σ²` is the Koide relation for
  `σ = s/√3`, `π = (x - y)/√2`, `η = (x + y - 2z)/√6`.

So the condition is obtained, but from a chosen form of the (super)potential, not from the
symmetry of the cube; and the same choice that gives it leaves the angle completely free.
-/

namespace FHQM

/-! ### Koide's superpotential -/

/-- Koide's `Z₂`-even superpotential on the three eigenvalues:
`(μ/2) q + (κ/2)(s q - (2/9) s³)`. -/
noncomputable def koideW (μ κ x y z : ℝ) : ℝ :=
  μ / 2 * (x ^ 2 + y ^ 2 + z ^ 2) +
    κ / 2 * ((x + y + z) * (x ^ 2 + y ^ 2 + z ^ 2) - 2 / 9 * (x + y + z) ^ 3)

/-- The partial derivative of `koideW` in its first eigenvalue. -/
noncomputable def koideF (μ κ x y z : ℝ) : ℝ :=
  μ * x + κ / 2 * ((x ^ 2 + y ^ 2 + z ^ 2) + 2 * (x + y + z) * x - 2 / 3 * (x + y + z) ^ 2)

theorem koideW_hasDerivAt (μ κ x y z : ℝ) :
    HasDerivAt (fun t => koideW μ κ t y z) (koideF μ κ x y z) x := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + y ^ 2 + z ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).add_const (y ^ 2)).add_const (z ^ 2)
  have h2 : HasDerivAt (fun t : ℝ => t + y + z) 1 x := by
    simpa using ((hasDerivAt_id x).add_const y).add_const z
  have h3 := h2.pow 3
  have h4 := h2.mul h1
  have h5 := (h1.const_mul (μ / 2)).add ((h4.sub (h3.const_mul (2 / 9))).const_mul (κ / 2))
  unfold koideW koideF
  convert h5 using 1
  ring

theorem koideW_swap12 (μ κ x y z : ℝ) : koideW μ κ x y z = koideW μ κ y x z := by
  unfold koideW; ring

theorem koideW_swap13 (μ κ x y z : ℝ) : koideW μ κ x y z = koideW μ κ z y x := by
  unfold koideW; ring

theorem koideW_hasDerivAt₂ (μ κ x y z : ℝ) :
    HasDerivAt (fun t => koideW μ κ x t z) (koideF μ κ y x z) y := by
  have : (fun t => koideW μ κ x t z) = fun t => koideW μ κ t x z := by
    funext t; exact koideW_swap12 μ κ x t z
  rw [this]; exact koideW_hasDerivAt μ κ y x z

theorem koideW_hasDerivAt₃ (μ κ x y z : ℝ) :
    HasDerivAt (fun t => koideW μ κ x y t) (koideF μ κ z y x) z := by
  have : (fun t => koideW μ κ x y t) = fun t => koideW μ κ t y x := by
    funext t; exact koideW_swap13 μ κ x y t
  rw [this]; exact koideW_hasDerivAt μ κ z y x

/-- At a stationary point of Koide's superpotential with two different eigenvalues, the sum is
fixed by the couplings and the Koide relation holds. -/
theorem koide_of_superpotential {μ κ x y z : ℝ} (hκ : κ ≠ 0) (hxy : x ≠ y)
    (h1 : koideF μ κ x y z = 0) (h2 : koideF μ κ y x z = 0) (h3 : koideF μ κ z y x = 0) :
    μ = -κ * (x + y + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 = 2 / 3 * (x + y + z) ^ 2 := by
  unfold koideF at h1 h2 h3
  have e : (μ + κ * (x + y + z)) * (x - y) = 0 := by linear_combination h1 - h2
  have hμ : μ + κ * (x + y + z) = 0 := (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr hxy)
  have e2 : κ * (3 / 2 * (x ^ 2 + y ^ 2 + z ^ 2) - (x + y + z) ^ 2) = 0 := by
    linear_combination h1 + h2 + h3 - (x + y + z) * hμ
  have hq := (mul_eq_zero.mp e2).resolve_left hκ
  exact ⟨by linarith, by linarith⟩

theorem koide_of_superpotential_Q {μ κ x y z : ℝ} (hκ : κ ≠ 0) (hμ : μ ≠ 0) (hxy : x ≠ y)
    (h1 : koideF μ κ x y z = 0) (h2 : koideF μ κ y x z = 0) (h3 : koideF μ κ z y x = 0) :
    koideQ x y z = 2 / 3 := by
  obtain ⟨hm, hq⟩ := koide_of_superpotential hκ hxy h1 h2 h3
  have hs : x + y + z ≠ 0 := by
    intro h; apply hμ; rw [hm, h]; ring
  rw [koideQ, hq]
  field_simp

/-! ### The angle is a flat direction -/

/-- Every point with the right sum on the Koide cone is stationary. -/
theorem koide_superpotential_flat {μ κ x y z : ℝ} (hμ : μ = -κ * (x + y + z))
    (hK : x ^ 2 + y ^ 2 + z ^ 2 = 2 / 3 * (x + y + z) ^ 2) :
    koideF μ κ x y z = 0 ∧ koideF μ κ y x z = 0 ∧ koideF μ κ z y x = 0 := by
  unfold koideF
  subst hμ
  refine ⟨?_, ?_, ?_⟩ <;> linear_combination (κ / 2) * hK

open Real in
/-- Every point of the Brannen circle with `3M = -μ/κ` is stationary, whatever the angle `θ`. -/
theorem koide_superpotential_circle (κ M θ : ℝ) :
    koideF (-3 * κ * M) κ (M * (1 + √2 * cos θ)) (M * (1 + √2 * cos (θ + 2 * π / 3)))
        (M * (1 + √2 * cos (θ + 4 * π / 3))) = 0 ∧
    koideF (-3 * κ * M) κ (M * (1 + √2 * cos (θ + 2 * π / 3))) (M * (1 + √2 * cos θ))
        (M * (1 + √2 * cos (θ + 4 * π / 3))) = 0 ∧
    koideF (-3 * κ * M) κ (M * (1 + √2 * cos (θ + 4 * π / 3)))
        (M * (1 + √2 * cos (θ + 2 * π / 3))) (M * (1 + √2 * cos θ)) = 0 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs := design_sum θ
  have hq := design_sum_sq θ
  apply koide_superpotential_flat
  · linear_combination (κ * M * √2) * hs
  · linear_combination (M ^ 2 * √2 ^ 2) * hq + (-2 * M ^ 2 * √2 - 2 / 3 * M ^ 2 * √2 ^ 2 *
      (cos θ + cos (θ + 2 * π / 3) + cos (θ + 4 * π / 3))) * hs +
      (3 / 2 * M ^ 2) * h2

/-! ### Control 1: the angle-dependent cubic term -/

/-- The cube of the traceless part, `T₃ = Σ (vᵢ - s/3)³`: the cubic invariant that depends on
the angle. -/
noncomputable def koideT3 (x y z : ℝ) : ℝ :=
  (x - (x + y + z) / 3) ^ 3 + (y - (x + y + z) / 3) ^ 3 + (z - (x + y + z) / 3) ^ 3

/-- One third of the partial derivative of `koideT3`. -/
noncomputable def koideG (x y z : ℝ) : ℝ :=
  (x - (x + y + z) / 3) ^ 2 -
    ((x - (x + y + z) / 3) ^ 2 + (y - (x + y + z) / 3) ^ 2 + (z - (x + y + z) / 3) ^ 2) / 3

theorem koideT3_hasDerivAt (x y z : ℝ) :
    HasDerivAt (fun t => koideT3 t y z) (3 * koideG x y z) x := by
  have hs : HasDerivAt (fun t : ℝ => (t + y + z) / 3) (1 / 3) x := by
    simpa using (((hasDerivAt_id x).add_const y).add_const z).div_const 3
  have h1 := ((hasDerivAt_id' x).sub hs).pow 3
  have h2 := ((hasDerivAt_const x y).sub hs).pow 3
  have h3 := ((hasDerivAt_const x z).sub hs).pow 3
  have h := (h1.add h2).add h3
  unfold koideT3 koideG
  convert h using 1
  norm_num
  ring

/-- On the Brannen circle `T₃` is `(3/√2) M³ cos 3θ`: it is the term that feels the angle. -/
theorem koideT3_brannen (M θ : ℝ) :
    koideT3 (M * (1 + √2 * Real.cos θ)) (M * (1 + √2 * Real.cos (θ + 2 * Real.pi / 3)))
        (M * (1 + √2 * Real.cos (θ + 4 * Real.pi / 3))) =
      3 * √2 / 2 * M ^ 3 * Real.cos (3 * θ) := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcs := Real.sin_sq_add_cos_sq θ
  rw [Real.cos_three_mul, Real.cos_add, Real.cos_add, cos_two_pi_div_three, sin_two_pi_div_three,
    cos_four_pi_div_three, sin_four_pi_div_three]
  unfold koideT3
  linear_combination (M ^ 3 * √2 * (3 * Real.cos θ ^ 3 - 9 / 4 * Real.cos θ)) * h2 +
    (-3 / 4 * M ^ 3 * √2 ^ 3 * Real.cos θ * Real.sin θ ^ 2) * hr +
    (-9 / 4 * M ^ 3 * √2 ^ 3 * Real.cos θ) * hcs

/-- With the angle-dependent cubic term present (any `γ ≠ 0`), every stationary point has two
equal eigenvalues. -/
theorem flux_term_forces_degeneracy {μ κ γ x y z : ℝ} (hγ : γ ≠ 0)
    (h1 : koideF μ κ x y z + γ * koideG x y z = 0)
    (h2 : koideF μ κ y x z + γ * koideG y x z = 0)
    (h3 : koideF μ κ z x y + γ * koideG z x y = 0) :
    x = y ∨ x = z ∨ y = z := by
  by_cases hxy : x = y
  · exact Or.inl hxy
  by_cases hxz : x = z
  · exact Or.inr (Or.inl hxz)
  right; right
  unfold koideF koideG at h1 h2 h3
  have e12 : (x - y) * ((μ + κ * (x + y + z)) + γ * ((x + y + z) / 3 - z)) = 0 := by
    linear_combination h1 - h2
  have e13 : (x - z) * ((μ + κ * (x + y + z)) + γ * ((x + y + z) / 3 - y)) = 0 := by
    linear_combination h1 - h3
  have a12 := (mul_eq_zero.mp e12).resolve_left (sub_ne_zero.mpr hxy)
  have a13 := (mul_eq_zero.mp e13).resolve_left (sub_ne_zero.mpr hxz)
  have e : γ * (y - z) = 0 := by linear_combination a12 - a13
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hγ)

/-! ### Control 2: general couplings -/

/-- Partial derivative of the general cubic function of `s` and `q`,
`W = A s² + B q + C s³ + D s q`. -/
noncomputable def genF (A B C D x y z : ℝ) : ℝ :=
  2 * A * (x + y + z) + 2 * B * x + 3 * C * (x + y + z) ^ 2 +
    D * ((x ^ 2 + y ^ 2 + z ^ 2) + 2 * (x + y + z) * x)

theorem koideF_eq_genF (μ κ x y z : ℝ) :
    koideF μ κ x y z = genF 0 (μ / 2) (-κ / 9) (κ / 2) x y z := by
  unfold koideF genF; ring

theorem general_even_stationary {A B C D x y z : ℝ} (hxy : x ≠ y)
    (h1 : genF A B C D x y z = 0) (h2 : genF A B C D y x z = 0) (h3 : genF A B C D z x y = 0) :
    B = -D * (x + y + z) ∧
      D * (x ^ 2 + y ^ 2 + z ^ 2) = -(2 * A * (x + y + z) + 3 * C * (x + y + z) ^ 2) := by
  unfold genF at h1 h2 h3
  have e : (B + D * (x + y + z)) * (x - y) = 0 := by linear_combination (h1 - h2) / 2
  have hB : B + D * (x + y + z) = 0 := (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr hxy)
  refine ⟨by linarith, ?_⟩
  linear_combination (h1 + h2 + h3) / 3 - (2 / 3 * (x + y + z)) * hB

/-- With general couplings the value of `Q` at a stationary point is set by the couplings. -/
theorem general_even_Q {A B C D x y z : ℝ} (hB : B ≠ 0) (hD : D ≠ 0) (hxy : x ≠ y)
    (h1 : genF A B C D x y z = 0) (h2 : genF A B C D y x z = 0) (h3 : genF A B C D z x y = 0) :
    koideQ x y z = 2 * A / B - 3 * C / D := by
  obtain ⟨hb, hq⟩ := general_even_stationary hxy h1 h2 h3
  have hs : x + y + z ≠ 0 := by
    intro h; apply hB; rw [hb, h]; ring
  have hq' : x ^ 2 + y ^ 2 + z ^ 2 = -(2 * A * (x + y + z) + 3 * C * (x + y + z) ^ 2) / D := by
    rw [eq_div_iff hD]; linear_combination hq
  rw [koideQ, hq', hb]
  field_simp
  ring

/-- Adding a `(tr φ)²` term `A s²` to Koide's superpotential shifts `Q` from `2/3` to
`2/3 + 4A/μ`. -/
theorem extra_trace_term_shifts_Q {A μ κ x y z : ℝ} (hμ : μ ≠ 0) (hκ : κ ≠ 0) (hxy : x ≠ y)
    (h1 : genF A (μ / 2) (-κ / 9) (κ / 2) x y z = 0)
    (h2 : genF A (μ / 2) (-κ / 9) (κ / 2) y x z = 0)
    (h3 : genF A (μ / 2) (-κ / 9) (κ / 2) z x y = 0) :
    koideQ x y z = 2 / 3 + 4 * A / μ := by
  rw [general_even_Q (by positivity) (by positivity) hxy h1 h2 h3]
  field_simp
  ring

/-! ### The non-supersymmetric potential -/

/-- Koide's potential `V = m R + (λ/2) R² + η σ² D`, `R = σ² + π² + η²`, `D = π² + η²`
(`p`, `e` stand for `π`, `η`; `c` is the coupling `η`). -/
noncomputable def koideV (m lam c σ p e : ℝ) : ℝ :=
  m * (σ ^ 2 + p ^ 2 + e ^ 2) + lam / 2 * (σ ^ 2 + p ^ 2 + e ^ 2) ^ 2 + c * σ ^ 2 * (p ^ 2 + e ^ 2)

theorem koideV_hasDerivAt_sigma (m lam c σ p e : ℝ) :
    HasDerivAt (fun t => koideV m lam c t p e)
      (2 * σ * (m + lam * (σ ^ 2 + p ^ 2 + e ^ 2) + c * (p ^ 2 + e ^ 2))) σ := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + p ^ 2 + e ^ 2) (2 * σ) σ := by
    simpa using ((hasDerivAt_pow 2 σ).add_const (p ^ 2)).add_const (e ^ 2)
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * σ) σ := by
    simpa using hasDerivAt_pow 2 σ
  have h := ((h1.const_mul m).add ((h1.pow 2).const_mul (lam / 2))).add
    ((h2.const_mul c).mul_const (p ^ 2 + e ^ 2))
  unfold koideV
  convert h using 1
  norm_num
  ring

theorem koideV_hasDerivAt_pi (m lam c σ p e : ℝ) :
    HasDerivAt (fun t => koideV m lam c σ t e)
      (2 * p * (m + lam * (σ ^ 2 + p ^ 2 + e ^ 2) + c * σ ^ 2)) p := by
  have h1 : HasDerivAt (fun t : ℝ => σ ^ 2 + t ^ 2 + e ^ 2) (2 * p) p := by
    simpa using ((hasDerivAt_pow 2 p).const_add (σ ^ 2)).add_const (e ^ 2)
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2 + e ^ 2) (2 * p) p := by
    simpa using (hasDerivAt_pow 2 p).add_const (e ^ 2)
  have h := ((h1.const_mul m).add ((h1.pow 2).const_mul (lam / 2))).add
    (h2.const_mul (c * σ ^ 2))
  unfold koideV
  convert h using 1
  norm_num
  ring

theorem koideV_swap (m lam c σ p e : ℝ) : koideV m lam c σ p e = koideV m lam c σ e p := by
  unfold koideV; ring

theorem koideV_hasDerivAt_eta (m lam c σ p e : ℝ) :
    HasDerivAt (fun t => koideV m lam c σ p t)
      (2 * e * (m + lam * (σ ^ 2 + e ^ 2 + p ^ 2) + c * σ ^ 2)) e := by
  have : (fun t => koideV m lam c σ p t) = fun t => koideV m lam c σ t p := by
    funext t; exact koideV_swap m lam c σ p t
  rw [this]; exact koideV_hasDerivAt_pi m lam c σ e p

/-- A stationary point of Koide's potential with non-zero singlet and doublet has
`π² + η² = σ²`, and the scale is `σ² = -m/(2λ + η)`. -/
theorem koide_of_potential {m lam c σ p e : ℝ} (hc : c ≠ 0) (hσ : σ ≠ 0) (hd : p ≠ 0 ∨ e ≠ 0)
    (h1 : 2 * σ * (m + lam * (σ ^ 2 + p ^ 2 + e ^ 2) + c * (p ^ 2 + e ^ 2)) = 0)
    (h2 : 2 * p * (m + lam * (σ ^ 2 + p ^ 2 + e ^ 2) + c * σ ^ 2) = 0)
    (h3 : 2 * e * (m + lam * (σ ^ 2 + e ^ 2 + p ^ 2) + c * σ ^ 2) = 0) :
    p ^ 2 + e ^ 2 = σ ^ 2 ∧ (2 * lam + c) * σ ^ 2 = -m := by
  have a1 : m + lam * (σ ^ 2 + p ^ 2 + e ^ 2) + c * (p ^ 2 + e ^ 2) = 0 :=
    (mul_eq_zero.mp h1).resolve_left (mul_ne_zero two_ne_zero hσ)
  have a2 : m + lam * (σ ^ 2 + p ^ 2 + e ^ 2) + c * σ ^ 2 = 0 := by
    rcases hd with hp | he
    · exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero hp)
    · have := (mul_eq_zero.mp h3).resolve_left (mul_ne_zero two_ne_zero he)
      linear_combination this
  have e0 : c * (p ^ 2 + e ^ 2 - σ ^ 2) = 0 := by linear_combination a1 - a2
  have hD : p ^ 2 + e ^ 2 = σ ^ 2 := sub_eq_zero.mp ((mul_eq_zero.mp e0).resolve_left hc)
  exact ⟨hD, by linear_combination a2 - lam * hD⟩

/-- General quartic potential in `S = σ²` and `D = π² + η²`: the two stationarity conditions give
one relation, which involves the couplings. -/
theorem quartic_general {m1 m2 l1 l2 l3 S D : ℝ}
    (h1 : m1 + 2 * l1 * S + l3 * D = 0) (h2 : m2 + 2 * l2 * D + l3 * S = 0) :
    (2 * l1 - l3) * S - (2 * l2 - l3) * D = m2 - m1 := by
  linear_combination h1 - h2

/-- If the potential is symmetric under the exchange `σ² ↔ D`, then `D = σ²`. -/
theorem quartic_exchange_symmetric {m l l3 S D : ℝ} (hl : l3 ≠ 2 * l)
    (h1 : m + 2 * l * S + l3 * D = 0) (h2 : m + 2 * l * D + l3 * S = 0) : D = S := by
  have e : (2 * l - l3) * (S - D) = 0 := by linear_combination h1 - h2
  have h := (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (Ne.symm hl))
  linarith

/-- Without the exchange symmetry the same equations have solutions with `D ≠ σ²`. -/
theorem quartic_counterexample :
    ∃ m1 m2 l1 l2 l3 S D : ℝ, 0 < S ∧ 0 < D ∧ m1 + 2 * l1 * S + l3 * D = 0 ∧
      m2 + 2 * l2 * D + l3 * S = 0 ∧ D ≠ S :=
  ⟨-2, -4, 1, 1, 0, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### Dictionary: singlet and doublet of the three eigenvalues -/

theorem singlet_sq (x y z : ℝ) : ((x + y + z) / √3) ^ 2 = (x + y + z) ^ 2 / 3 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]

theorem doublet_sq (x y z : ℝ) :
    ((x - y) / √2) ^ 2 + ((x + y - 2 * z) / √6) ^ 2 =
      (x ^ 2 + y ^ 2 + z ^ 2) - (x + y + z) ^ 2 / 3 := by
  rw [div_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  ring

/-- The Koide relation says: the doublet and the singlet have equal weight. -/
theorem koide_iff_doublet_eq_singlet {x y z : ℝ} (h : x + y + z ≠ 0) :
    koideQ x y z = 2 / 3 ↔
      ((x - y) / √2) ^ 2 + ((x + y - 2 * z) / √6) ^ 2 = ((x + y + z) / √3) ^ 2 := by
  rw [koide_iff_equal_split h, doublet_sq, singlet_sq]
  constructor <;> intro h' <;> linarith

end FHQM
