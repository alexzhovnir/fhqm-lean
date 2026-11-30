/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.KoideMassPlane

/-!
# `2/9` with a coefficient that is not free: zero-point energy of a sewn field

In `FHQM.KoideSquare` the number `2/9` appeared as a sum over the harmonics of a circle,
`Σ (1 − cos(2πn/3))/(πn)²`, multiplied by an undetermined coefficient (the `λ_B` of
arXiv:2605.10245: an endpoint charge and a stiffness). Here the same sum is recognised as a quantity
of ordinary quantum field theory in which nothing can be adjusted: the zero-point energy
`Σ ħω/2` of a free massless field on a circle of radius `R`, in units `ħc/R`.

* `hurwitz_neg_one`, `zeta_neg_one`: the regularised sum `Σ_{n ≥ 0} (n + x) = −B₂(x)/2`.
* `zero_point_twisted`: a complex scalar whose boundary condition is twisted by a fraction `x` of
  a turn has frequencies `|n + x|`, `n ∈ ℤ`, and vacuum energy `x(1 − x) − 1/6`.
* `zero_point_third`: a twist by a third of a turn costs exactly `2/9`.
* `triple_cover_modes`, `triple_cover_cost`: the same number without any twist angle. One real
  field on the circle wound three times has the frequencies `n/3`, i.e. `n`, `n + 1/3`, `n + 2/3`;
  its vacuum energy is `−1/36`, against `−3/12` for three separate copies. The difference — the
  cost of sewing three copies into one by the cyclic shift `S` — is `2/9`.
* `cover_cost`, `replica_three`: for `N` copies and central charge `c` the cost is
  `(c/12)(N − 1/N)`. This is the scaling dimension of the operator that permutes the copies
  cyclically (twist fields of orbifold conformal field theory; branch-point twist fields of the
  replica method).
* `permutation_twist_sum`: per chirality it is the sum of the `Z_N` twist weights
  `(1/4)(k/N)(1 − k/N)` of the eigen-combinations of the copies.
* `replica_green_iff`: this cost coincides with the one-step value `(N − 1)/N²` of
  `green_link_generations` only for `N = 3` (`N(N + 1) = 12`); `level_weight_iff`: the same holds
  for the weight `(N² − 1)/(4N²)` of the fundamental representation of `SU(N)` at level `N`.
* `hex_fixed_points`, `hex_fixed_count`: the rotation by `120°` of the triangular lattice has
  exactly three fixed points on the torus, `0`, `(2 + ω)/3`, `2(2 + ω)/3`. In the `Z₃` orbifold a
  twist operator of dimension `1/9 + 1/9` sits at each of them.
* `sewn_units`: in the units of the sewn circle (radius `3R`) the cost is `2/3`: the loop phase
  `3δ` and the hop phase `δ` are one energy measured in two quanta.
* `periodic_dirac_cover_cost`, `cover_cost_sector`: the number depends on the boundary condition
  of the field: for a periodic Dirac field the cost is `−4/9`.
* `cone_scale_free`: on the cone with apex angle `120°` the cost of unfolding times the light
  time from the apex is `2/3` at every distance.
* `ramp_is_twist`: the mass ramp `1 − (1 − t)²` of `FHQM.KoideMassPlane` is the vacuum energy of
  a field whose twist grows at a constant rate from none to half a turn.
* `mass_ramp_kinetic`: along the ramp of `FHQM.KoideMassPlane` the kinetic part of the phase is
  `1/3`, so the phase `2/3` means: the total phase of the cycle is one radian.

What is **not** derived: the cost is an energy, and an angle needs a time. `δ = 2/9` requires the
time `R/c` (one radian of the circle), equivalently `δ = cost / (ħc/R)`. The free coefficient of
the earlier formulation is thus traded for a time; the number of assumptions is unchanged.
-/

namespace FHQM

open Real HurwitzZeta

/-! ## Regularised mode sums -/

/-- `B₂(z) = z² − z + 1/6` over the complex numbers. -/
theorem bernoulli_two_eval_complex (z : ℂ) :
    (Polynomial.map (algebraMap ℚ ℂ) (Polynomial.bernoulli 2)).eval z = z ^ 2 - z + 1 / 6 := by
  simp [Polynomial.bernoulli_def, Finset.sum_range_succ, bernoulli_one, bernoulli_two,
    Polynomial.eval_monomial]
  ring

/-- The regularised sum of the frequencies `n + x`, `n ≥ 0`: `ζ(−1, x) = −B₂(x)/2`. -/
theorem hurwitz_neg_one (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    hurwitzZeta (x : UnitAddCircle) (-1) = -((x : ℂ) ^ 2 - x + 1 / 6) / 2 := by
  have h := hurwitzZeta_neg_nat (k := 1) one_ne_zero hx
  simp only [Nat.cast_one, Nat.reduceAdd] at h
  rw [bernoulli_two_eval_complex] at h
  rw [h]
  ring

/-- `ζ(−1) = −1/12`: the zero-point energy of one real massless field on a circle, in units
`ħc/R` (frequencies `|n|`, half a quantum each, both signs of `n`). -/
theorem zeta_neg_one : riemannZeta (-1) = -1 / 12 := by
  have h := hurwitz_neg_one 0 ⟨le_refl 0, zero_le_one⟩
  rw [QuotientAddGroup.mk_zero, hurwitzZeta_zero] at h
  rw [h]
  norm_num

/-- **Zero-point energy of a twisted field.** A complex massless scalar on a circle whose boundary
condition is twisted by a fraction `x` of a turn has the frequencies `|n + x|`, `n ∈ ℤ`
(`n + x` for `n ≥ 0` and `n + 1 − x` for the rest), two oscillators per mode. The regularised sum
of the zero-point energies is `x(1 − x) − 1/6`, in units `ħc/R`. -/
theorem zero_point_twisted (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    hurwitzZeta (x : UnitAddCircle) (-1) + hurwitzZeta ((1 - x : ℝ) : UnitAddCircle) (-1) =
      ((x * (1 - x) - 1 / 6 : ℝ) : ℂ) := by
  have hx' : (1 - x) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [hurwitz_neg_one x hx, hurwitz_neg_one (1 - x) hx']
  push_cast
  ring

/-- **A twist by a third of a turn costs `2/9`.** Vacuum energy with the twist minus the vacuum
energy without it (`2 ζ(−1)`), in units `ħc/R`. No coupling constant enters. -/
theorem zero_point_third :
    hurwitzZeta ((1 / 3 : ℝ) : UnitAddCircle) (-1) + hurwitzZeta ((2 / 3 : ℝ) : UnitAddCircle) (-1)
      - 2 * riemannZeta (-1) = 2 / 9 := by
  rw [hurwitz_neg_one (1 / 3) ⟨by norm_num, by norm_num⟩,
    hurwitz_neg_one (2 / 3) ⟨by norm_num, by norm_num⟩, zeta_neg_one]
  push_cast
  norm_num

/-! ## Three copies sewn into one -/

/-- **Modes of the thrice-wound circle.** One real field on a circle three times as long has the
frequencies `n/3`; they are the frequencies `n`, `n + 1/3`, `n + 2/3` of an untwisted field and of
a complex field twisted by a third of a turn. Regularised: `ζ(−1) + ζ(−1, 1/3) + ζ(−1, 2/3) =
ζ(−1)/3`. -/
theorem triple_cover_modes :
    riemannZeta (-1) + hurwitzZeta ((1 / 3 : ℝ) : UnitAddCircle) (-1) +
      hurwitzZeta ((2 / 3 : ℝ) : UnitAddCircle) (-1) = 1 / 3 * riemannZeta (-1) := by
  rw [hurwitz_neg_one (1 / 3) ⟨by norm_num, by norm_num⟩,
    hurwitz_neg_one (2 / 3) ⟨by norm_num, by norm_num⟩, zeta_neg_one]
  push_cast
  norm_num

/-- **The cost of sewing three copies into one is `2/9`.** Vacuum energy of one field on the
thrice-wound circle, `ζ(−1)/3 = −1/36`, minus that of three separate copies, `3ζ(−1) = −1/4`. -/
theorem triple_cover_cost : 1 / 3 * riemannZeta (-1) - 3 * riemannZeta (-1) = 2 / 9 := by
  rw [zeta_neg_one]
  norm_num

/-- For `N` copies of a field with vacuum energy `−c/12` per circle: `(c/12)(N − 1/N)`. -/
theorem cover_cost (c N : ℝ) : 1 / N * (-(c / 12)) - N * (-(c / 12)) = c / 12 * (N - 1 / N) := by
  ring

/-- Three copies, `c = 1` (one Dirac field, or one real scalar): `2/9`. -/
theorem replica_three : (1 : ℝ) / 12 * (3 - 1 / 3) = 2 / 9 := by norm_num

/-- In the units of the sewn circle (radius `3R`) the same cost is `2/3`. -/
theorem sewn_units : (3 : ℝ) * ((1 : ℝ) / 12 * (3 - 1 / 3)) = 2 / 3 := by norm_num

theorem sum_range_id_real (n : ℕ) : ∑ k ∈ Finset.range n, (k : ℝ) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_range_sq_real (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 = (n - 1) * n * (2 * n - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- **The cost of sewing is the sum of the twist costs.** The cyclic shift of `N` copies of a real
field is diagonal on the combinations `Σ_j e^{2πijk/N} φ_j`, which it twists by `k/N` of a turn.
Each contributes `(1/4)(k/N)(1 − k/N)` per chirality, and the sum is `(1/24)(N − 1/N)`. -/
theorem permutation_twist_sum (N : ℕ) (hN : N ≠ 0) :
    ∑ k ∈ Finset.range N, (1 / 4 : ℝ) * (k / N) * (1 - k / N) = 1 / 24 * (N - 1 / N) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have h : ∀ k : ℕ, (1 / 4 : ℝ) * (k / N) * (1 - k / N) =
      1 / (4 * N) * k - 1 / (4 * (N : ℝ) ^ 2) * (k : ℝ) ^ 2 := by
    intro k
    field_simp
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_range_id_real,
    sum_range_sq_real]
  field_simp
  ring

/-- **Only three generations.** The cost of sewing `N` copies, `(1/12)(N − 1/N)`, equals the
one-step value `(N − 1)/N²` of `green_link_generations` iff `N = 3` (for `N > 1`): the condition
is `N(N + 1) = 12`. -/
theorem replica_green_iff (N : ℝ) (hN : 1 < N) :
    1 / 12 * (N - 1 / N) = (N - 1) / N ^ 2 ↔ N = 3 := by
  have h0 : N ≠ 0 := by linarith
  constructor
  · intro e
    have e' : (N - 1) * (N - 3) * (N + 4) = 0 := by
      field_simp at e
      linear_combination e
    have h1 : N - 1 ≠ 0 := by linarith
    have h4 : N + 4 ≠ 0 := by linarith
    have h3 : N - 3 = 0 := by
      rcases mul_eq_zero.mp e' with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact absurd h h1
        · exact h
      · exact absurd h h4
    linarith
  · rintro rfl
    norm_num

/-- The conformal weight of the fundamental representation of `SU(N)` at level `N`,
`C₂/(2N) = (N² − 1)/(4N²)`, equals `(N − 1)/N²` iff `N = 3` (for `N > 1`). At `N = 3` it is
`2/9`. -/
theorem level_weight_iff (N : ℝ) (hN : 1 < N) :
    (N ^ 2 - 1) / (4 * N ^ 2) = (N - 1) / N ^ 2 ↔ N = 3 := by
  have h0 : N ≠ 0 := by linarith
  constructor
  · intro e
    have e' : (N - 1) * (N - 3) = 0 := by
      field_simp at e
      linear_combination e
    rcases mul_eq_zero.mp e' with h | h
    · linarith
    · linarith
  · rintro rfl
    norm_num

/-- **The boundary condition matters.** A periodic Dirac field has the vacuum energy `−2ζ(−1) =
+1/6` on one circle (the filled sea, two chiralities); sewing three copies then costs
`(1/3)(1/6) − 3(1/6) = −4/9`, not `2/9`. The value `2/9` belongs to the sector with vacuum energy
`−1/12`: periodic bosons or antiperiodic fermions. -/
theorem periodic_dirac_cover_cost :
    1 / 3 * (-2 * riemannZeta (-1)) - 3 * (-2 * riemannZeta (-1)) = -4 / 9 := by
  rw [zeta_neg_one]
  norm_num

/-- For any vacuum energy `E₀` per circle the cost of sewing `N` copies is `(1/N − N) E₀`. -/
theorem cover_cost_sector (E₀ N : ℝ) : 1 / N * E₀ - N * E₀ = (1 / N - N) * E₀ := by ring

/-- **Scale-free form.** Three sheets meeting at a point form a cone with apex angle `120°`; the
circle at the distance `ρ` from the apex has the radius `ρ/3`, and the light time from the apex is
`ρ`. The cost of unfolding, `(2/9)/(ρ/3)`, times that time is `2/3` for every `ρ`. -/
theorem cone_scale_free (ρ : ℝ) (h : ρ ≠ 0) : 2 / 9 / (ρ / 3) * ρ = 2 / 3 := by
  field_simp
  norm_num

/-! ## Three fixed points of the triangular lattice -/

/-- **Fixed points of the rotation by `120°`.** For `ω² + ω + 1 = 0` the points `k (2 + ω)/3`
are moved by the rotation `z ↦ ωz` by the lattice vector `−k`: on the torus `ℂ/ℤ[ω]` they are
fixed. -/
theorem hex_fixed_points (ω : ℂ) (h : ω ^ 2 + ω + 1 = 0) (k : ℂ) :
    ω * (k * (2 + ω) / 3) = k * (2 + ω) / 3 - k := by
  linear_combination (k / 3) * h

/-- There are exactly three of them: the index of `(1 − ω) ℤ[ω]` in `ℤ[ω]` is the norm
`(1 − ω)(1 − ω²) = 3`. -/
theorem hex_fixed_count (ω : ℂ) (h : ω ^ 2 + ω + 1 = 0) : (1 - ω) * (1 - ω ^ 2) = 3 := by
  linear_combination (ω - 2) * h

/-! ## The unit of the cycle -/

/-- **The ramp of `FHQM.KoideMassPlane` is the same parabola.** As the twist grows from none to
half a turn, the vacuum energy `x(1 − x)` rises to `1/4`, and in units of that maximum it is the
mass ramp `1 − (1 − t)²` with `t = 2x`: a twist growing at a constant rate (a flux threaded through
the ring at a constant rate, i.e. a constant force along the circle) reproduces the cycle. -/
theorem ramp_is_twist (x : ℝ) : x * (1 - x) / (1 / 4) = 1 - (1 - 2 * x) ^ 2 := by ring

/-- Along the ramp of `FHQM.KoideMassPlane` the kinetic part of the phase is `∫₀¹ (1 − t)² dt =
1/3`. With `mass_ramp_phase` (`2/3`) and `mass_ramp` the total phase of the cycle is one radian,
shared as `1/3 + 2/3` (the virial theorem for a linear potential). -/
theorem mass_ramp_kinetic : ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 = 1 / 3 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => t - t ^ 2 + t ^ 3 / 3) ((1 - x) ^ 2) x := by
    intro x _
    have h := ((hasDerivAt_id' x).sub (hasDerivAt_pow 2 x)).add ((hasDerivAt_pow 3 x).div_const 3)
    convert h using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num

end FHQM
