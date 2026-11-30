/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.Basic

/-!
# A stable "synthetic life" model: contracting driven modes

The original simulator (`fhuft/CODE/SINTETIC_LIFE_v2`) used the flow
`dX_i/dt = -ω_i X_{i-1} + (C X)_i - γ X_i + drive`, whose cyclic term has eigenvalues with positive
real part larger than the damping, so every run grew until it hit a hard clip.

Here the state is a vector of complex mode amplitudes with the discrete-time law

  `x_{t+1} i = ∑ j, M i j * x_t j + d_t i`,     `∑ j, ‖M i j‖ ≤ q < 1` for every `i`

(each mode rotates and decays, `M i i = ρ e^{iω}`, and the couplings are weak enough).  For this
law the properties the simulator was meant to show are theorems:

* `traj_bounded` — no runaway: a box `‖x i‖ ≤ B` with `q B + D ≤ B` is never left
  (take `B = D / (1 - q)`), so no clipping is needed;
* `traj_contract` — identity does not depend on the initial state: two copies with the same `M`
  and drive approach each other like `q ^ t`.  A "child" that inherits `M` and the drive converges
  to the parent's attractor: replication is the copying of parameters;
* `traj_noise` — identity survives noise: a perturbation of size `ε` per step moves the state by
  at most `ε / (1 - q)`, for all time;
* `log_ratio_rescale` — the log-amplitude invariants `log ‖x i‖ - log ‖x j‖` do not change when
  the whole state is rescaled.

The simulation and the control tests live in `synlife/`.
-/

namespace FHQM.SynLife

variable {ι : Type*} [Fintype ι]

/-- One step of the driven linear law. -/
def step (M : ι → ι → ℂ) (d : ι → ℂ) (x : ι → ℂ) : ι → ℂ := fun i => ∑ j, M i j * x j + d i

/-- The trajectory started at `x0` under the time-dependent drive `d`. -/
def traj (M : ι → ι → ℂ) (d : ℕ → ι → ℂ) (x0 : ι → ℂ) : ℕ → ι → ℂ
  | 0 => x0
  | t + 1 => step M (d t) (traj M d x0 t)

theorem lin_bound {M : ι → ι → ℂ} {q B : ℝ} (hq : ∀ i, ∑ j, ‖M i j‖ ≤ q) {x : ι → ℂ}
    (hx : ∀ j, ‖x j‖ ≤ B) (hB : 0 ≤ B) (i : ι) : ‖∑ j, M i j * x j‖ ≤ q * B :=
  calc ‖∑ j, M i j * x j‖ ≤ ∑ j, ‖M i j * x j‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖M i j‖ * B := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hx j) (norm_nonneg _)
    _ = (∑ j, ‖M i j‖) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ q * B := mul_le_mul_of_nonneg_right (hq i) hB

/-- No runaway: an invariant box. -/
theorem traj_bounded {M : ι → ι → ℂ} {d : ℕ → ι → ℂ} {q B D : ℝ}
    (hq : ∀ i, ∑ j, ‖M i j‖ ≤ q) (hd : ∀ t i, ‖d t i‖ ≤ D) (hB : 0 ≤ B) (hfix : q * B + D ≤ B)
    {x0 : ι → ℂ} (h0 : ∀ i, ‖x0 i‖ ≤ B) : ∀ t i, ‖traj M d x0 t i‖ ≤ B := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    intro i
    calc ‖traj M d x0 (t + 1) i‖ ≤ ‖∑ j, M i j * traj M d x0 t j‖ + ‖d t i‖ := norm_add_le _ _
      _ ≤ q * B + D := add_le_add (lin_bound hq ih hB i) (hd t i)
      _ ≤ B := hfix

/-- Two trajectories whose drives differ by at most `ε` stay within `E`, if `q E + ε ≤ E`. -/
theorem traj_noise {M : ι → ι → ℂ} {d d' : ℕ → ι → ℂ} {q ε E : ℝ}
    (hq : ∀ i, ∑ j, ‖M i j‖ ≤ q) (hd : ∀ t i, ‖d t i - d' t i‖ ≤ ε) (hE : 0 ≤ E)
    (hfix : q * E + ε ≤ E) {x0 y0 : ι → ℂ} (h0 : ∀ i, ‖x0 i - y0 i‖ ≤ E) :
    ∀ t i, ‖traj M d x0 t i - traj M d' y0 t i‖ ≤ E := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    intro i
    have key : traj M d x0 (t + 1) i - traj M d' y0 (t + 1) i =
        ∑ j, M i j * (traj M d x0 t j - traj M d' y0 t j) + (d t i - d' t i) := by
      simp only [traj, step, mul_sub, Finset.sum_sub_distrib]; ring
    rw [key]
    calc _ ≤ ‖∑ j, M i j * (traj M d x0 t j - traj M d' y0 t j)‖ + ‖d t i - d' t i‖ :=
          norm_add_le _ _
      _ ≤ q * E + ε := add_le_add (lin_bound hq ih hE i) (hd t i)
      _ ≤ E := hfix

/-- Same law, same drive: the distance between two copies shrinks like `q ^ t`. -/
theorem traj_contract {M : ι → ι → ℂ} {d : ℕ → ι → ℂ} {q Δ : ℝ}
    (hq : ∀ i, ∑ j, ‖M i j‖ ≤ q) (hq0 : 0 ≤ q) (hΔ : 0 ≤ Δ) {x0 y0 : ι → ℂ}
    (h0 : ∀ i, ‖x0 i - y0 i‖ ≤ Δ) : ∀ t i, ‖traj M d x0 t i - traj M d y0 t i‖ ≤ q ^ t * Δ := by
  intro t
  induction t with
  | zero => intro i; simp only [traj, pow_zero, one_mul]; exact h0 i
  | succ t ih =>
    intro i
    have key : traj M d x0 (t + 1) i - traj M d y0 (t + 1) i =
        ∑ j, M i j * (traj M d x0 t j - traj M d y0 t j) := by
      simp only [traj, step, mul_sub, Finset.sum_sub_distrib]; ring
    rw [key, pow_succ, mul_comm (q ^ t) q, mul_assoc]
    exact lin_bound hq ih (mul_nonneg (pow_nonneg hq0 t) hΔ) i

/-- Log-amplitude invariants are unchanged by a global rescaling of the state. -/
theorem log_ratio_rescale {c x y : ℂ} (hc : c ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.log ‖c * x‖ - Real.log ‖c * y‖ = Real.log ‖x‖ - Real.log ‖y‖ := by
  rw [norm_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.2 hc) (norm_ne_zero_iff.2 hx),
    Real.log_mul (norm_ne_zero_iff.2 hc) (norm_ne_zero_iff.2 hy)]
  ring

end FHQM.SynLife
