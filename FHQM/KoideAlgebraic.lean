/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.KoideDirac

/-!
# No algebraic mechanism gives the angle `2/9` exactly

Brannen's roots `x_k = 1 + √2 cos(δ + 2πk/3)` are the three roots of one cubic,
`t³ − 3t² + (3/2) t − e₃ = 0`, whose constant term is `e₃ = (√2 cos 3δ − 1)/2`
(`lepton_cubic`, `lepton_cubic_generations`; the product is `koide_product` of
`FHQM.KoideInvariants`). The first two coefficients are Koide's relation; the angle sits only in
the constant term.

For `δ = 2/9` the constant term is `(√2 cos(2/3) − 1)/2`. By the Lindemann–Weierstrass theorem
`cos(2/3)` is transcendental. Mathlib does not contain that theorem, so here it is an explicit
hypothesis `hLW`, not an axiom:
* `lepton_product_transcendental`: then the product of the three roots is transcendental;
* `lepton_root_transcendental`: then at least one of the three roots is transcendental.

So no mechanism in which the three `√m_k` (in units of their mean) are roots of a polynomial with
rational or algebraic coefficients — a polynomial potential or superpotential with such couplings,
a finite group — can give `δ = 2/9` exactly; it can only come close. Together with
`rational_radian_infinite_order` (`FHQM.KoideExtremal`: `e^{2i/9}` is not a root of unity) this
leaves two possibilities: a phase `e^{iS}` with a rational action `S` in units of `ħ`, or a free
angle parameter. Neither is an explanation of the value.
-/

namespace FHQM

open Real

/-- The cubic of the Brannen roots at Koide's modulus: `x³ − 3x² + (3/2)x = (√2 cos 3θ − 1)/2`. -/
theorem lepton_cubic (θ : ℝ) :
    (1 + √2 * Real.cos θ) ^ 3 - 3 * (1 + √2 * Real.cos θ) ^ 2 + 3 / 2 * (1 + √2 * Real.cos θ) =
      √2 / 2 * Real.cos (3 * θ) - 1 / 2 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [Real.cos_three_mul]
  linear_combination (√2 * Real.cos θ ^ 3) * h2

/-- The three generations are the three roots of the same cubic: its constant term does not change
when `θ` is shifted by `2π/3`. -/
theorem lepton_cubic_generations (θ : ℝ) :
    Real.cos (3 * (θ + 2 * π / 3)) = Real.cos (3 * θ) ∧
      Real.cos (3 * (θ + 4 * π / 3)) = Real.cos (3 * θ) := by
  refine ⟨?_, ?_⟩
  · rw [show 3 * (θ + 2 * π / 3) = 3 * θ + 2 * π by ring, Real.cos_add_two_pi]
  · rw [show 3 * (θ + 4 * π / 3) = 3 * θ + 2 * π + 2 * π by ring, Real.cos_add_two_pi,
      Real.cos_add_two_pi]

/-- `√2` is algebraic. -/
theorem isAlgebraic_sqrt_two : IsAlgebraic ℚ (√2 : ℝ) := by
  apply IsAlgebraic.of_pow (n := 2) (by norm_num)
  have h : (√2 : ℝ) ^ 2 = algebraMap ℚ ℝ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    simp
  rw [h]
  exact isAlgebraic_algebraMap _

/-- **The constant term of the lepton cubic is transcendental**, if `cos(2/3)` is (the
Lindemann–Weierstrass theorem, taken here as a hypothesis). -/
theorem lepton_product_transcendental (hLW : Transcendental ℚ (Real.cos (2 / 3))) :
    Transcendental ℚ ((1 + √2 * Real.cos (2 / 9)) * (1 + √2 * Real.cos (2 / 9 + 2 * π / 3)) *
      (1 + √2 * Real.cos (2 / 9 + 4 * π / 3))) := by
  rw [koide_product, show (3 : ℝ) * (2 / 9) = 2 / 3 by norm_num]
  intro hAlg
  apply hLW
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have e : Real.cos (2 / 3) =
      (√2 / 2 * Real.cos (2 / 3) - 1 / 2 + algebraMap ℚ ℝ (1 / 2)) * √2 := by
    have hm : algebraMap ℚ ℝ (1 / 2) = 1 / 2 := by simp
    rw [hm]
    linear_combination (-(Real.cos (2 / 3)) / 2) * h2
  rw [e]
  exact (hAlg.add (isAlgebraic_algebraMap _)).mul isAlgebraic_sqrt_two

/-- **At least one of the three lepton roots is transcendental** (under the same hypothesis): the
three numbers `√m_k` in units of their mean cannot all be algebraic if `δ = 2/9`. -/
theorem lepton_root_transcendental (hLW : Transcendental ℚ (Real.cos (2 / 3))) :
    Transcendental ℚ (1 + √2 * Real.cos (2 / 9)) ∨
      Transcendental ℚ (1 + √2 * Real.cos (2 / 9 + 2 * π / 3)) ∨
        Transcendental ℚ (1 + √2 * Real.cos (2 / 9 + 4 * π / 3)) := by
  by_contra h
  rw [not_or, not_or] at h
  obtain ⟨h1, h2, h3⟩ := h
  have a1 : IsAlgebraic ℚ (1 + √2 * Real.cos (2 / 9)) := by
    by_contra c
    exact h1 c
  have a2 : IsAlgebraic ℚ (1 + √2 * Real.cos (2 / 9 + 2 * π / 3)) := by
    by_contra c
    exact h2 c
  have a3 : IsAlgebraic ℚ (1 + √2 * Real.cos (2 / 9 + 4 * π / 3)) := by
    by_contra c
    exact h3 c
  exact lepton_product_transcendental hLW ((a1.mul a2).mul a3)

/-- For comparison, the massless point `3δ = π/4` is algebraic: the constant term vanishes
(`koide_product_zero`), and the cubic is `t (t² − 3t + 3/2)` with roots `0, (3 ± √3)/2`. -/
theorem massless_cubic_roots :
    ((3 + √3) / 2 : ℝ) ^ 2 - 3 * ((3 + √3) / 2) + 3 / 2 = 0 ∧
      ((3 - √3) / 2 : ℝ) ^ 2 - 3 * ((3 - √3) / 2) + 3 / 2 = 0 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_⟩
  · linear_combination (1 / 4 : ℝ) * h3
  · linear_combination (1 / 4 : ℝ) * h3

end FHQM
