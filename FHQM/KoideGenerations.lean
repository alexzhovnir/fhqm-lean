/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.KoideModular

/-!
# The lepton numbers as functions of the number of generations

`FHQM.KoideAiry` found the two numbers of the charged-lepton spectrum — Koide's `|b|²/a² = 1/2` and
the flux `Φ = 2/3` — as the data of one critical point of the cubic `t³/3 − t`, whose fibre is the
three generations. This file records what happens for `N` generations, with the polynomial
`t^N/N − t` (the `A_{N−1}` singularity at unit deformation). Its fibre has `N` points over `ℂ`;
over `ℝ` it has at most three (the derivative `t^{N−1} − 1` has at most two real roots), so for
`N ≥ 4` "`N` generations" is formal.

* `polyW`, `polyW_three`, `polyW_one`, `polyW_hasDerivAt`, `polyW_second`: the critical point
  `t = 1` has value `−(N−1)/N` and second derivative `N − 1`;
  so the hopping probability is `1/(N−1)` and the flux is `(N−1)/N`, i.e. the angle per hop is
  `(N−1)/N²`. For `N = 3`: `1/2`, `2/3`, `2/9`.

Several coincidences among the lepton numbers hold exactly at `N = 3`; they are not all the same
equation, and not all independent:

* `generations_koide`: the hopping probability equals Koide's `1/2` iff `N = 3` (the equation
  `N − 1 = 2`);
* `generations_flux_eq_Q`: "the flux equals Koide's ratio" (`Q_N = (1 + 2/(N−1))/N`) iff `N = 3`
  (a quadratic in `N − 1` with roots `2` and `−1`; the formula for `Q_N` is meaningful for `N ≥ 3`
  only — at `N = 2` it gives `3/2`, above the maximum `1` of Koide's ratio);
* `generations_casimir`: the flux `(N−1)/N` equals `C_F/2 = (N²−1)/(4N)`, the string tension of
  two-dimensional `SU(N)` gauge theory in units of `g²`, iff `N = 3` (the equation `N + 1 = 4`, a
  different one);
* `generations_chebyshev`: it equals `2/N`, the critical value of the Chebyshev family, iff `N = 3`
  (`N − 1 = 2` again; but at `N = 3` the Chebyshev polynomial *is* this cubic,
  `t³/3 − t = (2/3) T₃(t/2)`, so this is not an independent coincidence).

This is a statement about the structure of the numbers, not a derivation: the unit deformation
(`Λ = 1` of `FHQM.KoideAiry`) is still assumed. The Casimir coincidence cannot explain the phase
either: in the unit-cell model the phase is `(2/3) f²` (`FHQM.KoideUnitCell`), so a string tension
`(2/3) g²` would enter through `f`, not as the `2/3` itself.

* `csPoly`, `airyW_cs`, `cs_number`, `cs_level`: by an affine change of variables the cubic is the
  Chern–Simons number `3t² − 2t³` along the path between two neighbouring gauge vacua. Every cubic
  with two real critical points is affinely equivalent to `t³/3 − t`, so this identification
  carries no information by itself (the critical values of `3t² − 2t³` are `0` and `1`); it is
  recorded as a dictionary, not as evidence.

* `virial_linear`: for a power-law potential `rⁿ` the action per period is `2n/(n+2)` of
  energy × period; it is `2/3` iff the potential is linear.
-/

namespace FHQM

/-- The polynomial of the `A_{N−1}` singularity at unit deformation. -/
noncomputable def polyW (N : ℕ) (t : ℝ) : ℝ := t ^ N / N - t

theorem polyW_three (t : ℝ) : polyW 3 t = airyW t := by
  simp [polyW, airyW]

/-- The critical value: `−(N−1)/N`. -/
theorem polyW_one (N : ℕ) (hN : N ≠ 0) : polyW N 1 = -(((N : ℝ) - 1) / N) := by
  have h : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  simp only [polyW, one_pow]
  field_simp
  ring

theorem polyW_hasDerivAt (N : ℕ) (hN : N ≠ 0) (t : ℝ) :
    HasDerivAt (polyW N) (t ^ (N - 1) - 1) t := by
  have hc : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have h := ((hasDerivAt_pow N t).div_const (N : ℝ)).sub (hasDerivAt_id t)
  have e : polyW N = fun x : ℝ => x ^ N / (N : ℝ) - id x := rfl
  rw [e]
  convert h using 1
  field_simp

/-- The second derivative at the critical point `t = 1` is `N − 1`. -/
theorem polyW_second (N : ℕ) :
    HasDerivAt (fun x : ℝ => x ^ (N - 1) - 1) (((N - 1 : ℕ) : ℝ) * (1 : ℝ) ^ (N - 1 - 1)) 1 :=
  (hasDerivAt_pow (N - 1) (1 : ℝ)).sub_const 1

/-- Hopping probability `1/(N−1)` equals Koide's `1/2` iff there are three generations. -/
theorem generations_koide (N : ℝ) (h : N ≠ 1) : 1 / (N - 1) = 1 / 2 ↔ N = 3 := by
  have hne : N - 1 ≠ 0 := sub_ne_zero.2 h
  constructor
  · intro e
    have hu : 1 / (N - 1) * (N - 1) = 1 := one_div_mul_cancel hne
    rw [e] at hu
    linarith
  · rintro rfl; norm_num

/-- "Flux equals `Q`": `(1 + 2/(N−1))/N = (N−1)/N` iff `N = 3`. -/
theorem generations_flux_eq_Q (N : ℝ) (h : 1 < N) :
    (1 + 2 * (1 / (N - 1))) / N = (N - 1) / N ↔ N = 3 := by
  have hN : N ≠ 0 := by linarith
  have hne : N - 1 ≠ 0 := by linarith
  have hinv : 1 / (N - 1) * (N - 1) = 1 := one_div_mul_cancel hne
  constructor
  · intro e
    have e' : 1 + 2 * (1 / (N - 1)) = N - 1 := (div_left_inj₀ hN).1 e
    have e3 : (N - 3) * N = 0 := by linear_combination (-(N - 1)) * e' + 2 * hinv
    rcases mul_eq_zero.1 e3 with h1 | h1
    · linarith
    · exact absurd h1 hN
  · rintro rfl; norm_num

/-- Archimedes' value `(N−1)/N` equals the Casimir value `(N²−1)/(4N)` of `SU(N)` iff `N = 3`. -/
theorem generations_casimir (N : ℝ) (h : 1 < N) :
    (N - 1) / N = (N ^ 2 - 1) / (4 * N) ↔ N = 3 := by
  have hN : N ≠ 0 := by linarith
  constructor
  · intro e
    rw [div_eq_div_iff hN (mul_ne_zero (by norm_num) hN)] at e
    have e3 : N * ((N - 1) * (N - 3)) = 0 := by linear_combination (-1 : ℝ) * e
    rcases mul_eq_zero.1 e3 with h1 | h1
    · exact absurd h1 hN
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · linarith
      · linarith
  · rintro rfl; norm_num

/-- … and the value `2/N` of the three-fold symmetric (Chebyshev) family iff `N = 3`. -/
theorem generations_chebyshev (N : ℝ) (h : 0 < N) : (N - 1) / N = 2 / N ↔ N = 3 := by
  have hN : N ≠ 0 := h.ne'
  constructor
  · intro e
    have e' : N - 1 = 2 := (div_left_inj₀ hN).1 e
    linarith
  · rintro rfl; norm_num

/-- Virial theorem for `V ∝ rⁿ`: action per period over energy × period is `2n/(n+2)`; this is
`2/3` iff the potential is linear. -/
theorem virial_linear (n : ℝ) (h : 0 < n) : 2 * n / (n + 2) = 2 / 3 ↔ n = 1 := by
  have hn : n + 2 ≠ 0 := by linarith
  constructor
  · intro e
    rw [div_eq_div_iff hn (by norm_num)] at e
    linarith
  · rintro rfl; norm_num

/-! ## The same cubic in gauge theory: the Chern–Simons number between two vacua -/

/-- The polynomial of the Chern–Simons form `tr(A dA + (2/3) A³)` along the straight path
`A = t·ω` from the trivial vacuum (`t = 0`) to a pure gauge (`t = 1`), up to normalization. -/
noncomputable def csPoly (t : ℝ) : ℝ := t ^ 2 - 2 / 3 * t ^ 3

/-- The cubic of the generations is this polynomial in the symmetric variable `s = 2t − 1`. This
is an affine change of variables — every cubic with two critical points is affinely equivalent to
`t³/3 − t` — not evidence of a common origin of the two `2/3`. -/
theorem airyW_cs (s : ℝ) : airyW s = 2 / 3 - 4 * csPoly ((1 + s) / 2) := by
  simp only [airyW, csPoly]; ring

/-- The normalized Chern–Simons number `3t² − 2t³` (`0` and `1` at the two vacua, `1/2` at the
top of the barrier) is `1/2 − (3/4)·f(s)`: the critical values `±2/3` are the two vacua. -/
theorem cs_number (s : ℝ) :
    3 * ((1 + s) / 2) ^ 2 - 2 * ((1 + s) / 2) ^ 3 = 1 / 2 - 3 / 4 * airyW s := by
  simp only [airyW]; ring

/-- On the level of the three generations (`f = (2/3) cos Φ`) the Chern–Simons number is
`sin²(Φ/2)`: degenerate masses at the vacuum, the point `Φ = π/2` at the top of the barrier. -/
theorem cs_level (Φ : ℝ) : 1 / 2 - 3 / 4 * (2 / 3 * Real.cos Φ) = Real.sin (Φ / 2) ^ 2 := by
  have h1 := Real.cos_sq (Φ / 2)
  have h2 := Real.sin_sq_add_cos_sq (Φ / 2)
  rw [show 2 * (Φ / 2) = Φ by ring] at h1
  linarith

end FHQM
