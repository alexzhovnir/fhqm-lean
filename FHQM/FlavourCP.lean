/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.FlavourColumn

/-!
# The CP phase in the cube and icosahedron patterns: octant ↔ sign of `cos δ`

Sum rules of Petcov–Titov (arXiv:2511.19408, eqs. (3) and (7)), with `s13 = sin²θ₁₃`,
`s23 = sin²θ₂₃`:

* pattern B1 (second column fixed, `|U_e2|² = a`, `θ₂₃° = 45°`): `cosDeltaB1 a s13 s23`;
  `a = 1/3` is TM2 (cube), `a = 1/(2+φ)` is the icosahedral golden-ratio case;
* pattern B2 with `|U_e1|² = 2/3` (TM1, cube): `cosDeltaTM1 s13 s23`.

The formulas are quoted from the paper (and checked numerically against its Table 2 in
`scripts/flavour_sumrule.py`); they are derived from the geometry in `FlavourPMNS`. What is proved
here is their structure:

* `b1_num`, `tm1_num`: the numerators factor through `(2 s23 - 1)`;
* `cosDeltaB1_eq`, `cosDeltaTM1_eq`: closed forms;
* `cosDeltaB1_zero`, `cosDeltaTM1_zero`: maximal atmospheric mixing gives `cos δ = 0`;
* `cosDeltaB1_neg_iff`, `cosDeltaTM1_pos_iff`: in B1 (TM2 and the icosahedral case) `cos δ < 0`
  exactly in the upper octant `s23 > 1/2`; in TM1 `cos δ > 0` exactly in the upper octant.

So within each pattern the octant of `θ₂₃` and the sign of `cos δ` are tied together, with opposite
correlations for the two cube patterns.
-/

namespace FHQM
open Real

/-- `cos δ` in pattern B1 with `θ₂₃° = π/4` (eq. (3) of arXiv:2511.19408). -/
noncomputable def cosDeltaB1 (a s13 s23 : ℝ) : ℝ :=
  -((1 - s13) * ((1 - a) * (1 - 1 / 2) - (1 - s23)) + a * ((1 - s23) - s13 * s23)) /
    (2 * √(s23 * (1 - s23) * s13) * √(a * ((1 - s13) - a)))

/-- `cos δ` in pattern B2 with `sin²θ₁₂° = 1/6`, `sin²θ₁₃° = 1/5` (TM1; eq. (7) of the paper). -/
noncomputable def cosDeltaTM1 (s13 s23 : ℝ) : ℝ :=
  ((1 - s13) * (1 / 6 - (1 - s23)) + (1 - 1 / 6) * (1 - 1 / 5) * ((1 - s23) - s13 * s23)) /
    (2 * √(s23 * (1 - s23) * s13) * √((1 - 1 / 6) * (1 - 1 / 5) * ((1 - s13) - (1 - 1 / 6) * (1 - 1 / 5))))

theorem b1_num (a s13 s23 : ℝ) :
    (1 - s13) * ((1 - a) * (1 - 1 / 2) - (1 - s23)) + a * ((1 - s23) - s13 * s23) =
      (2 * s23 - 1) * ((1 - a) - (1 + a) * s13) / 2 := by ring

theorem tm1_num (s13 s23 : ℝ) :
    (1 - s13) * (1 / 6 - (1 - s23)) + (1 - 1 / 6) * (1 - 1 / 5) * ((1 - s23) - s13 * s23) =
      (2 * s23 - 1) * (1 - 5 * s13) / 6 := by ring

theorem cosDeltaB1_eq (a s13 s23 : ℝ) :
    cosDeltaB1 a s13 s23 = -((2 * s23 - 1) * ((1 - a) - (1 + a) * s13) / 2) /
      (2 * √(s23 * (1 - s23) * s13) * √(a * ((1 - s13) - a))) := by
  rw [cosDeltaB1, b1_num]

theorem cosDeltaTM1_eq (s13 s23 : ℝ) :
    cosDeltaTM1 s13 s23 = (2 * s23 - 1) * (1 - 5 * s13) / 6 /
      (2 * √(s23 * (1 - s23) * s13) * √((1 - 1 / 6) * (1 - 1 / 5) * ((1 - s13) - (1 - 1 / 6) * (1 - 1 / 5)))) := by
  rw [cosDeltaTM1, tm1_num]

/-- Maximal atmospheric mixing gives maximal CP violation (`cos δ = 0`) in pattern B1. -/
theorem cosDeltaB1_zero (a s13 : ℝ) : cosDeltaB1 a s13 (1 / 2) = 0 := by
  rw [cosDeltaB1_eq]; norm_num

/-- Maximal atmospheric mixing gives `cos δ = 0` in TM1. -/
theorem cosDeltaTM1_zero (s13 : ℝ) : cosDeltaTM1 s13 (1 / 2) = 0 := by
  rw [cosDeltaTM1_eq]; norm_num

/-- B1 (TM2, golden ratio): `cos δ < 0` exactly in the upper octant. -/
theorem cosDeltaB1_neg_iff {a s13 s23 : ℝ} (ha : 0 < a) (h13 : 0 < s13) (h23 : 0 < s23)
    (h23' : s23 < 1) (hcol : a < 1 - s13) (hsmall : (1 + a) * s13 < 1 - a) :
    cosDeltaB1 a s13 s23 < 0 ↔ 1 / 2 < s23 := by
  have hden : 0 < 2 * √(s23 * (1 - s23) * s13) * √(a * ((1 - s13) - a)) := by
    have h1 : 0 < s23 * (1 - s23) * s13 := mul_pos (mul_pos h23 (by linarith)) h13
    have h2 : 0 < a * ((1 - s13) - a) := mul_pos ha (by linarith)
    have := Real.sqrt_pos.2 h1; have := Real.sqrt_pos.2 h2
    positivity
  have hk : 0 < (1 - a) - (1 + a) * s13 := by linarith
  rw [cosDeltaB1_eq, div_neg_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact absurd hden (not_lt.2 h.le)
    · by_contra hc
      have : (2 * s23 - 1) * ((1 - a) - (1 + a) * s13) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hk.le
      linarith
  · intro h
    right
    refine ⟨?_, hden⟩
    have : 0 < (2 * s23 - 1) * ((1 - a) - (1 + a) * s13) := mul_pos (by linarith) hk
    linarith

/-- TM1: `cos δ > 0` exactly in the upper octant. -/
theorem cosDeltaTM1_pos_iff {s13 s23 : ℝ} (h13 : 0 < s13) (h13' : s13 < 1 / 5) (h23 : 0 < s23)
    (h23' : s23 < 1) : 0 < cosDeltaTM1 s13 s23 ↔ 1 / 2 < s23 := by
  have hden : 0 < 2 * √(s23 * (1 - s23) * s13) *
      √((1 - 1 / 6) * (1 - 1 / 5) * ((1 - s13) - (1 - 1 / 6) * (1 - 1 / 5))) := by
    have h1 : 0 < s23 * (1 - s23) * s13 := mul_pos (mul_pos h23 (by linarith)) h13
    have h2 : (0 : ℝ) < (1 - 1 / 6) * (1 - 1 / 5) * ((1 - s13) - (1 - 1 / 6) * (1 - 1 / 5)) := by
      have : (0 : ℝ) < (1 - s13) - (1 - 1 / 6) * (1 - 1 / 5) := by norm_num; linarith
      positivity
    have := Real.sqrt_pos.2 h1; have := Real.sqrt_pos.2 h2
    positivity
  have hk : 0 < 1 - 5 * s13 := by linarith
  rw [cosDeltaTM1_eq, div_pos_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩)
    · by_contra hc
      have : (2 * s23 - 1) * (1 - 5 * s13) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hk.le
      linarith
    · exact absurd hden (not_lt.2 h.le)
  · intro h
    left
    refine ⟨?_, hden⟩
    have : 0 < (2 * s23 - 1) * (1 - 5 * s13) := mul_pos (by linarith) hk
    linarith

end FHQM
