/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.Basic

/-!
# Heat kernel on the circle: Jacobi identity and leading factor

`core.tex`: `lem:theta`, `th:pi`, appendix C (`def:appC-theta`, `lem:appC-leading`), for `d = 1`
(the `d`-torus trace is the `d`-th power of the circle trace).

* `thetaR s = Σ_{n∈ℤ} e^{-π s n²}` and the Jacobi identity `θ(s) = s^{-1/2} θ(1/s)`;
* `heatTrace t = Σ_k e^{-4π² t k²}` (spectrum of `-d²/dx²` on `ℝ/ℤ`) and its Poisson form
  `(4πt)^{-1/2} Σ_n e^{-n²/(4t)}`;
* leading factor with explicit remainder: `|K(t)·(4πt)^{1/2} - 1| ≤ 2e^{-1/(4t)}/(1 - e^{-1/(4t)})`,
  hence `K(t)·(4πt)^{1/2} → 1` as `t ↓ 0`;
* `heatLead (t/c) = √c · heatLead t`: rescaling time by **any** `c > 0` multiplies the leading
  factor by `√c`.

This is all true mathematics. What it does *not* do is single out `π` as the step in `S`;
see `FHQM.SStepFreedom`.
-/

namespace FHQM

open Real Filter Topology

/-- Real Jacobi theta function `θ(s) = Σ_{n∈ℤ} e^{-π s n²}`. -/
noncomputable def thetaR (s : ℝ) : ℝ := ∑' n : ℤ, Real.exp (-π * s * (n : ℝ) ^ 2)

/-- Jacobi identity `θ(s) = s^{-1/2} θ(1/s)` (`core.tex` `lem:theta`, `d = 1`). -/
theorem thetaR_jacobi {s : ℝ} (hs : 0 < s) : thetaR s = s ^ (-(1 / 2 : ℝ)) * thetaR (1 / s) := by
  have h := Real.tsum_exp_neg_mul_int_sq hs
  have h2 : thetaR (1 / s) = ∑' n : ℤ, Real.exp (-π / s * (n : ℝ) ^ 2) :=
    tsum_congr (fun n => by congr 1; ring)
  rw [h2, Real.rpow_neg hs.le, inv_eq_one_div]
  exact h

theorem thetaR_eq_jacobiTheta (s : ℝ) : (thetaR s : ℂ) = jacobiTheta (s * Complex.I) := by
  unfold thetaR jacobiTheta
  rw [Complex.ofReal_tsum]
  refine tsum_congr (fun n => ?_)
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  linear_combination (-(π : ℂ) * s * (n : ℂ) ^ 2) * Complex.I_mul_I

/-- `|θ(s) - 1| ≤ 2 e^{-πs} / (1 - e^{-πs})`. -/
theorem abs_thetaR_sub_one_le {s : ℝ} (hs : 0 < s) :
    |thetaR s - 1| ≤ 2 / (1 - Real.exp (-π * s)) * Real.exp (-π * s) := by
  have h := norm_jacobiTheta_sub_one_le (τ := s * Complex.I) (by simpa using hs)
  rw [← thetaR_eq_jacobiTheta] at h
  have him : ((s : ℂ) * Complex.I).im = s := by simp
  rw [him] at h
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast
  exact h

/-- Heat trace on the circle `ℝ/ℤ`: `K(t) = Σ_k e^{-4π² t k²}`. -/
noncomputable def heatTrace (t : ℝ) : ℝ := ∑' k : ℤ, Real.exp (-4 * π ^ 2 * t * (k : ℝ) ^ 2)

theorem heatTrace_eq_thetaR (t : ℝ) : heatTrace t = thetaR (4 * π * t) := by
  unfold heatTrace thetaR
  exact tsum_congr (fun k => by congr 1; ring)

theorem thetaR_inv_four_pi_mul {t : ℝ} (ht : 0 < t) :
    thetaR (1 / (4 * π * t)) = ∑' n : ℤ, Real.exp (-(n : ℝ) ^ 2 / (4 * t)) := by
  unfold thetaR
  refine tsum_congr (fun n => ?_)
  congr 1
  have := Real.pi_pos
  field_simp

/-- Poisson form of the heat trace (`core.tex` `def:appC-theta`, `d = 1`). -/
theorem heatTrace_poisson {t : ℝ} (ht : 0 < t) :
    heatTrace t = (4 * π * t) ^ (-(1 / 2 : ℝ)) *
      ∑' n : ℤ, Real.exp (-(n : ℝ) ^ 2 / (4 * t)) := by
  have hpos : 0 < 4 * π * t := by positivity
  rw [heatTrace_eq_thetaR, thetaR_jacobi hpos, thetaR_inv_four_pi_mul ht]

theorem heatTrace_mul_eq {t : ℝ} (ht : 0 < t) :
    heatTrace t * (4 * π * t) ^ (1 / 2 : ℝ) = thetaR (1 / (4 * π * t)) := by
  have hpos : 0 < 4 * π * t := by positivity
  rw [heatTrace_eq_thetaR, thetaR_jacobi hpos, mul_comm, ← mul_assoc, ← Real.rpow_add hpos]
  norm_num

/-- Leading factor of the heat trace with explicit exponentially small remainder
(`core.tex` `lem:appC-leading`, `d = 1`). -/
theorem heatTrace_leading {t : ℝ} (ht : 0 < t) :
    |heatTrace t * (4 * π * t) ^ (1 / 2 : ℝ) - 1| ≤
      2 / (1 - Real.exp (-1 / (4 * t))) * Real.exp (-1 / (4 * t)) := by
  have hpos : 0 < 4 * π * t := by positivity
  have h := abs_thetaR_sub_one_le (s := 1 / (4 * π * t)) (by positivity)
  have e : -π * (1 / (4 * π * t)) = -1 / (4 * t) := by
    have := Real.pi_pos
    field_simp
  rw [e] at h
  rw [heatTrace_mul_eq ht]
  exact h

/-- `K(t)·(4πt)^{1/2} → 1` as `t ↓ 0`. -/
theorem tendsto_heatTrace_leading :
    Tendsto (fun t => heatTrace t * (4 * π * t) ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 1) := by
  have hexp : Tendsto (fun t : ℝ => Real.exp (-1 / (4 * t))) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -1 / (4 * t)) (𝓝[>] 0) atBot := by
      have h2 := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop_of_neg
        (r := -(1 / 4 : ℝ)) (by norm_num)
      refine h2.congr (fun t => ?_)
      ring
    exact Real.tendsto_exp_atBot.comp h1
  have hg : Tendsto (fun t : ℝ =>
      2 / (1 - Real.exp (-1 / (4 * t))) * Real.exp (-1 / (4 * t))) (𝓝[>] 0) (𝓝 0) := by
    have := ((tendsto_const_nhds (x := (2 : ℝ))).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp) (by norm_num)).mul hexp
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ hg
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Real.norm_eq_abs]
  exact heatTrace_leading ht

/-- Leading factor `(4πt)^{-1/2}` of the circle heat trace. -/
noncomputable def heatLead (t : ℝ) : ℝ := (4 * π * t) ^ (-(1 / 2 : ℝ))

/-- Rescaling time by any `c > 0` multiplies the leading factor by `√c`. -/
theorem heatLead_rescale {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    heatLead (t / c) = Real.sqrt c * heatLead t := by
  unfold heatLead
  have h4 : 0 < 4 * π * t := by positivity
  rw [show 4 * π * (t / c) = (4 * π * t) / c by ring, Real.div_rpow h4.le hc.le,
    Real.rpow_neg hc.le, Real.sqrt_eq_rpow, div_inv_eq_mul, mul_comm]

/-- On the `d`-torus the leading factor is `heatLead t ^ d`, so the same rescaling multiplies
it by `(√c)^d = c^{d/2}` — a factor that depends on `d` (for `d = 2`, `c = π` it is `π`, not
`√π`), contrary to the "independent of `d`" remark in `core.tex` `th:appC-unique`. -/
theorem heatLead_rescale_pow {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (d : ℕ) :
    heatLead (t / c) ^ d = Real.sqrt c ^ d * heatLead t ^ d := by
  rw [heatLead_rescale hc ht, mul_pow]

end FHQM
