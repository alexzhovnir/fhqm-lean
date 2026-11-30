/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.HeatKernel
import FHQM.MainTheorem
import FHQM.Gauge

/-!
# The step in `S` is not fixed by the heat kernel

`core.tex` `th:pi` / `th:appC-unique` claim that the factor `√π` per step in `S` is the
*unique* normalization compatible with the heat kernel on the torus and its modular
(Jacobi) symmetry.

The paper's rule is: "one step `S ↦ S + 1` corresponds to the time rescaling `t ↦ t/π` of the
heat kernel, compatibly with its leading factor". We formalize this rule with an arbitrary
rescaling constant `c > 0` as `HeatStep c` (most charitable reading, `d = 1`: the mass ratio of
one `S`-step equals the ratio of leading factors `heatLead (t/c) / heatLead t`). Then:

* `heatStep_iff`: `HeatStep c` says exactly "the `S`-step is `√c`";
* `heatStep_pi_iff`: `HeatStep π ↔ SStepNormalization` — the rule with `c = π` **is** the axiom
  `ax:sstep` it is supposed to justify (the derivation is circular);
* `heatStep_consistent`: for **every** `c > 0` the rule `HeatStep c` is consistent with all the
  other postulates — nothing in the heat kernel or the Jacobi identity (`thetaR_jacobi`, which
  does not involve `c`) prefers `c = π`;
* `sStep_not_determined`: the `S`-step is independent of `LogAdditive` and `MinimalStep`;
* `mass_law_general`: with step `√c` the law reads `m = m₀ · φⁿ · c^{S/2}`;
* `residualAB_cross`: the invariants `R_ij` of `prop:inv` work for any bases, so they do not
  prefer `π` either.

So `π` in the mass law is a normalization choice, as `fhuft`'s own `FHQM_ALL_IN_ONE.tex` states
("fixed by a convention"). For a physically readable form of that choice see
`FHQM.GaussianModes`.
-/

namespace FHQM

open Real

variable {m : ℚ × ℚ → ℝ}

/-- The model `m(n,S) = φⁿ · (√c)^S`. -/
noncomputable def mModelC (c : ℝ) (x : ℚ × ℚ) : ℝ :=
  1 * phi ^ (x.1 : ℝ) * Real.sqrt c ^ (x.2 : ℝ)

theorem sStep_mModelC (c : ℝ) : sStep (mModelC c) = Real.sqrt c := by
  simp [sStep, mModelC]

theorem mModelC_spec {c : ℝ} (hc : 0 < c) :
    LogAdditive (mModelC c) ∧ MinimalStep (nStep (mModelC c)) ∧
      ∀ x ∈ Lam, mModelC c (x + (0, 1)) = mModelC c x * Real.sqrt c := by
  have hsp : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  refine ⟨LogAdditive.of_rep one_pos phi_pos hsp (fun _ _ => rfl), ?_, fun x _ => ?_⟩
  · have : nStep (mModelC c) = phi := by simp [nStep, mModelC]
    rw [this]; exact minimalStep_phi
  · simp only [mModelC, Prod.fst_add, Prod.snd_add, Rat.cast_add, Rat.cast_one, add_zero]
    rw [Real.rpow_add hsp, Real.rpow_one]; ring

theorem sStep_eq_of_step {s : ℝ} (h : LogAdditive m)
    (hs : ∀ x ∈ Lam, m (x + (0, 1)) = m x * s) : sStep m = s := by
  have := hs 0 Lam.zero_mem
  rw [zero_add] at this
  rw [sStep, this, mul_div_cancel_left₀ _ h.pos0.ne']

/-- The mass law with an arbitrary step `√c` in `S`: `m(n,S) = m₀ · φⁿ · c^{S/2}`.
`mass_law` is the case `c = π`. -/
theorem mass_law_general {c : ℝ} (hc : 0 < c) (h : LogAdditive m)
    (hs : ∀ x ∈ Lam, m (x + (0, 1)) = m x * Real.sqrt c) (hu : MinimalStep (nStep m)) :
    ∀ x ∈ Lam, m x = m 0 * phi ^ (x.1 : ℝ) * c ^ ((x.2 : ℝ) / 2) := by
  intro x hx
  rw [h.exp_form x hx, nStep_eq_phi hu, sStep_eq_of_step h hs, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hc.le]
  ring_nf

/-- The rule of `core.tex` `th:appC-unique` with rescaling constant `c` (most charitable
reading, `d = 1`): one step in `S` corresponds to `t ↦ t/c` in the heat kernel, and the mass
ratio of the step is the ratio of the leading factors. The paper takes `c = π`. -/
structure HeatStep (c : ℝ) (m : ℚ × ℚ → ℝ) : Prop where
  step : ∀ x ∈ Lam, ∀ t : ℝ, 0 < t → m (x + (0, 1)) * heatLead t = m x * heatLead (t / c)

theorem heatLead_pos {t : ℝ} (ht : 0 < t) : 0 < heatLead t := by
  unfold heatLead; positivity

/-- `HeatStep c` says exactly that the step in `S` is `√c`. -/
theorem heatStep_iff {c : ℝ} (hc : 0 < c) :
    HeatStep c m ↔ ∀ x ∈ Lam, m (x + (0, 1)) = m x * Real.sqrt c := by
  constructor
  · intro h x hx
    have h1 := h.step x hx 1 one_pos
    rw [heatLead_rescale hc one_pos] at h1
    have h2 : m (x + (0, 1)) * heatLead 1 = m x * Real.sqrt c * heatLead 1 := by
      rw [h1]; ring
    exact mul_right_cancel₀ (heatLead_pos one_pos).ne' h2
  · intro h
    refine ⟨fun x hx t ht => ?_⟩
    rw [heatLead_rescale hc ht, h x hx]; ring

/-- The paper's heat-kernel rule with `c = π` is equivalent to the axiom `ax:sstep`
it is meant to derive. -/
theorem heatStep_pi_iff : HeatStep π m ↔ SStepNormalization m :=
  (heatStep_iff Real.pi_pos).trans ⟨fun h => ⟨h⟩, fun h => h.step⟩

/-- For every `c > 0`, the rule `HeatStep c` is consistent with all the other postulates. -/
theorem heatStep_consistent {c : ℝ} (hc : 0 < c) :
    ∃ m : ℚ × ℚ → ℝ, LogAdditive m ∧ MinimalStep (nStep m) ∧ HeatStep c m :=
  ⟨mModelC c, (mModelC_spec hc).1, (mModelC_spec hc).2.1,
    (heatStep_iff hc).2 (mModelC_spec hc).2.2⟩

/-- The step in `S` is not determined by `LogAdditive` and `MinimalStep`. -/
theorem sStep_not_determined :
    ∃ m m' : ℚ × ℚ → ℝ, LogAdditive m ∧ MinimalStep (nStep m) ∧
      LogAdditive m' ∧ MinimalStep (nStep m') ∧ sStep m ≠ sStep m' := by
  refine ⟨mModelC 1, mModelC 4, (mModelC_spec one_pos).1, (mModelC_spec one_pos).2.1,
    (mModelC_spec (by norm_num)).1, (mModelC_spec (by norm_num)).2.1, ?_⟩
  rw [sStep_mModelC, sStep_mModelC, Ne, Real.sqrt_inj (by norm_num) (by norm_num)]
  norm_num

/-! ### The invariants `R_ij` do not depend on the value of the bases

`core.tex` `th:appC-unique` claims that a constant other than `π` "would break the
scheme and gauge invariance of the residuals `R_ij`". The residual algebra of `prop:inv` is a
polynomial identity valid for arbitrary bases `A = log u`, `B = log v`. -/

section AnyBase

variable {ι σ : Type*}

/-- Log-mass with arbitrary bases: `log mᵢ = log m₀ + nᵢ·A + (Sᵢ/2)·B + C_{σ(i)}`. -/
noncomputable def SectorModel.logMassAB (A B : ℝ) (M : SectorModel ι σ) (i : ι) : ℝ :=
  M.logm0 + (M.n i : ℝ) * A + (M.S i : ℝ) / 2 * B + M.C (M.sector i)

/-- Residual `R_ij` with arbitrary bases. -/
noncomputable def residualAB (A B : ℝ) (logm : ι → ℝ) (n S : ι → ℚ) (i j : ι) : ℝ :=
  (logm i - logm j) - (((n i : ℝ) - n j) * A + ((S i : ℝ) - S j) / 2 * B)

theorem logMassAB_canonical (M : SectorModel ι σ) :
    M.logMassAB (Real.log phi) (Real.log π) = M.logMass := rfl

/-- `prop:inv` holds verbatim for any bases: `R_ij = C_σ - C_τ`. -/
theorem residualAB_cross (A B : ℝ) (M : SectorModel ι σ) (i j : ι) :
    residualAB A B (M.logMassAB A B) M.n M.S i j = M.C (M.sector i) - M.C (M.sector j) := by
  unfold residualAB SectorModel.logMassAB; ring

end AnyBase

end FHQM
