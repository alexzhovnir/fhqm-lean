import FHQM.HeatKernel
open FHQM Filter Topology

example (s : ℝ) (hs : 0 < s) : thetaR s = s ^ (-(1 / 2 : ℝ)) * thetaR (1 / s) := thetaR_jacobi hs
example (s : ℝ) (hs : 0 < s) :
    |thetaR s - 1| ≤ 2 / (1 - Real.exp (-Real.pi * s)) * Real.exp (-Real.pi * s) :=
  abs_thetaR_sub_one_le hs
example (t : ℝ) (ht : 0 < t) :
    heatTrace t = (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) *
      ∑' n : ℤ, Real.exp (-(n : ℝ) ^ 2 / (4 * t)) := heatTrace_poisson ht
example (t : ℝ) (ht : 0 < t) :
    |heatTrace t * (4 * Real.pi * t) ^ (1 / 2 : ℝ) - 1| ≤
      2 / (1 - Real.exp (-1 / (4 * t))) * Real.exp (-1 / (4 * t)) := heatTrace_leading ht
example : Tendsto (fun t => heatTrace t * (4 * Real.pi * t) ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 1) :=
  tendsto_heatTrace_leading
example (c t : ℝ) (hc : 0 < c) (ht : 0 < t) : heatLead (t / c) = Real.sqrt c * heatLead t :=
  heatLead_rescale hc ht
-- rescaling by 4 doubles the leading factor: nothing singles out π
example (t : ℝ) (ht : 0 < t) : heatLead (t / 4) = 2 * heatLead t := by
  rw [heatLead_rescale (by norm_num) ht]
  have : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [this]

/-- info: 'FHQM.heatTrace_poisson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms heatTrace_poisson
/--
info: 'FHQM.tendsto_heatTrace_leading' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms tendsto_heatTrace_leading

-- on a d-torus the leading factor is heatLead ^ d: the same rule gives (√c)^d, which depends on d
example (c t : ℝ) (hc : 0 < c) (ht : 0 < t) (d : ℕ) :
    heatLead (t / c) ^ d = Real.sqrt c ^ d * heatLead t ^ d := heatLead_rescale_pow hc ht d
-- d = 2, c = π: the step would be π, not √π
example (t : ℝ) (ht : 0 < t) : heatLead (t / Real.pi) ^ 2 = Real.pi * heatLead t ^ 2 := by
  rw [heatLead_rescale_pow Real.pi_pos ht, Real.sq_sqrt Real.pi_pos.le]
/-- info: 'FHQM.thetaR_jacobi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms thetaR_jacobi
