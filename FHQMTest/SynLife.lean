import FHQM.SynLife
open FHQM.SynLife

-- no runaway: with row sums ≤ q and drive ≤ D, the box B (q B + D ≤ B) is invariant
example (M : Fin 3 → Fin 3 → ℂ) (d : ℕ → Fin 3 → ℂ) (q B D : ℝ)
    (hq : ∀ i, ∑ j, ‖M i j‖ ≤ q) (hd : ∀ t i, ‖d t i‖ ≤ D) (hB : 0 ≤ B) (hfix : q * B + D ≤ B)
    (x0 : Fin 3 → ℂ) (h0 : ∀ i, ‖x0 i‖ ≤ B) : ∀ t i, ‖traj M d x0 t i‖ ≤ B :=
  traj_bounded hq hd hB hfix h0
-- identity independent of the initial state / replication by copying parameters
example (M : Fin 3 → Fin 3 → ℂ) (d : ℕ → Fin 3 → ℂ) (q Δ : ℝ) (hq : ∀ i, ∑ j, ‖M i j‖ ≤ q)
    (hq0 : 0 ≤ q) (hΔ : 0 ≤ Δ) (x0 y0 : Fin 3 → ℂ) (h0 : ∀ i, ‖x0 i - y0 i‖ ≤ Δ) :
    ∀ t i, ‖traj M d x0 t i - traj M d y0 t i‖ ≤ q ^ t * Δ := traj_contract hq hq0 hΔ h0
-- robustness to noise
example (M : Fin 3 → Fin 3 → ℂ) (d d' : ℕ → Fin 3 → ℂ) (q ε E : ℝ)
    (hq : ∀ i, ∑ j, ‖M i j‖ ≤ q) (hd : ∀ t i, ‖d t i - d' t i‖ ≤ ε) (hE : 0 ≤ E)
    (hfix : q * E + ε ≤ E) (x0 : Fin 3 → ℂ) :
    ∀ t i, ‖traj M d x0 t i - traj M d' x0 t i‖ ≤ E :=
  traj_noise hq hd hE hfix (fun i => by simpa using hE)
example (c x y : ℂ) (hc : c ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.log ‖c * x‖ - Real.log ‖c * y‖ = Real.log ‖x‖ - Real.log ‖y‖ :=
  log_ratio_rescale hc hx hy

/-- info: 'FHQM.SynLife.traj_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms traj_contract
/-- info: 'FHQM.SynLife.traj_noise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms traj_noise
