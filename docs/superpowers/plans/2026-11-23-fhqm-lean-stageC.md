# FHQM Lean Stage C (origin of π) Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Machine-check the heat-kernel mathematics behind the paper's π-claim, prove it does not fix π, and replace the opaque `√π` postulate by the Gaussian-quadrature postulate with a Fock-space justification of `α = 1`.

**Architecture:** Four new modules in `FHQM/` on top of stage A, each with a test file in `FHQMTest/` (theorem restatements + `#guard_msgs in #print axioms`). No existing theorem statement changes.

**Tech Stack:** Lean v4.36.0, Mathlib v4.36.0 (`Real.tsum_exp_neg_mul_int_sq`, `norm_jacobiTheta_sub_one_le`, `GaussianFourier.integral_rexp_neg_mul_sq_norm`, `NormedSpace.expSeries_div_hasSum_exp`).

**Spec:** `docs/superpowers/specs/2026-11-23-fhqm-lean-stageC-design.md`

## Global Constraints

- No `sorry`, `admit`, user `axiom`, `native_decide`; `#print axioms` ⊆ `{propext, Classical.choice, Quot.sound}`.
- Docs must never say "π is derived": `GaussianModes 1 m ↔ SStepNormalization m` is proved and stated.
- Postulates only as hypotheses with docstrings (physical meaning + source: paper label or "new, not in fhuft").
- Each task ends with `lake build && bash scripts/check_forbidden.sh` green and a commit.

## Review Focus

- `HeatStep` must be a fair reading of `th:appC-unique`; docstring states it is the most charitable (`d = 1`) reading.
- Half-integer points: `mass_law_general` / `mass_law_of_modes` tested at `(1/2, 1/2)`.
- `gaussVol α 0 = 1` and `d = 0` case of `GaussianModes.count` consistent (test).
- `vacuum_overlap_of_eigen` must not assume the Gaussian form (hypotheses: eigen-equation + normalization only).
- The measure in `∫ z : ℂ` is the standard Lebesgue measure on `ℂ` (test restates with `MeasureTheory.volume`).

---

### Task C1: HeatKernel

**Files:** Create `FHQM/HeatKernel.lean`, `FHQMTest/HeatKernel.lean`; add imports to `FHQM.lean`, `FHQMTest.lean`.

**Interfaces — Produces** (namespace `FHQM`, `π = Real.pi`):
- `thetaR (s : ℝ) : ℝ := ∑' n : ℤ, Real.exp (-π * s * (n : ℝ) ^ 2)`
- `thetaR_jacobi {s} (hs : 0 < s) : thetaR s = s ^ (-(1 / 2 : ℝ)) * thetaR (1 / s)`
- `abs_thetaR_sub_one_le {s} (hs : 0 < s) : |thetaR s - 1| ≤ 2 / (1 - Real.exp (-π * s)) * Real.exp (-π * s)`
- `heatTrace (t : ℝ) : ℝ := ∑' k : ℤ, Real.exp (-4 * π ^ 2 * t * (k : ℝ) ^ 2)`
- `heatTrace_poisson {t} (ht : 0 < t) : heatTrace t = (4 * π * t) ^ (-(1 / 2 : ℝ)) * ∑' n : ℤ, Real.exp (-(n : ℝ) ^ 2 / (4 * t))`
- `heatTrace_leading {t} (ht : 0 < t) : |heatTrace t * (4 * π * t) ^ (1 / 2 : ℝ) - 1| ≤ 2 / (1 - Real.exp (-1 / (4 * t))) * Real.exp (-1 / (4 * t))`
- `tendsto_heatTrace_leading : Tendsto (fun t => heatTrace t * (4 * π * t) ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 1)`
- `heatLead (t : ℝ) : ℝ := (4 * π * t) ^ (-(1 / 2 : ℝ))`
- `heatLead_rescale {c t} (hc : 0 < c) (ht : 0 < t) : heatLead (t / c) = Real.sqrt c * heatLead t`

- [ ] Test (`example`s of every item; axioms guard on `heatTrace_poisson`, `tendsto_heatTrace_leading`) → build FAIL (missing module).
- [ ] Implement; `abs_thetaR_sub_one_le` via `(thetaR s : ℂ) = jacobiTheta (s * I)` and `norm_jacobiTheta_sub_one_le`.
- [ ] Build + forbidden check PASS; commit `feat(HeatKernel): Jacobi/Poisson identity and leading factor of the circle heat trace`.

### Task C2: SStepFreedom

**Files:** Create `FHQM/SStepFreedom.lean`, `FHQMTest/SStepFreedom.lean`.

**Interfaces — Consumes:** `LogAdditive`, `LogAdditive.exp_form`, `LogAdditive.of_rep`, `nStep`, `sStep`, `MinimalStep`, `minimalStep_phi`, `eq_phi_of_minimalStep`, `SStepNormalization`, `heatLead`, `heatLead_rescale`.
**Produces:**
- `mModelC (c : ℝ) (x : ℚ × ℚ) : ℝ := 1 * phi ^ (x.1 : ℝ) * Real.sqrt c ^ (x.2 : ℝ)`
- `mModelC_spec {c} (hc : 0 < c) : LogAdditive (mModelC c) ∧ MinimalStep (nStep (mModelC c)) ∧ ∀ x ∈ Lam, mModelC c (x + (0, 1)) = mModelC c x * Real.sqrt c`
- `mass_law_general {c} (hc : 0 < c) (h : LogAdditive m) (hs : ∀ x ∈ Lam, m (x + (0, 1)) = m x * Real.sqrt c) (hu : MinimalStep (nStep m)) : ∀ x ∈ Lam, m x = m 0 * phi ^ (x.1 : ℝ) * c ^ ((x.2 : ℝ) / 2)`
- `structure HeatStep (c : ℝ) (m : ℚ × ℚ → ℝ) : Prop` — field `step : ∀ x ∈ Lam, ∀ t : ℝ, 0 < t → m (x + (0, 1)) * heatLead t = m x * heatLead (t / c)`
- `heatStep_iff {c} (hc : 0 < c) : HeatStep c m ↔ ∀ x ∈ Lam, m (x + (0, 1)) = m x * Real.sqrt c`
- `heatStep_pi_iff : HeatStep π m ↔ SStepNormalization m`
- `heatStep_consistent {c} (hc : 0 < c) : ∃ m, LogAdditive m ∧ MinimalStep (nStep m) ∧ HeatStep c m`
- `sStep_not_determined : ∃ m m' : ℚ × ℚ → ℝ, LogAdditive m ∧ MinimalStep (nStep m) ∧ LogAdditive m' ∧ MinimalStep (nStep m') ∧ sStep m ≠ sStep m'`

- [ ] Test (all items; fermion instance of `mass_law_general` at `(1/2, 1/2)` giving `c ^ (1/4 : ℝ)`; axioms guards on `heatStep_pi_iff`, `sStep_not_determined`) → FAIL.
- [ ] Implement. Build + check PASS; commit `feat(SStepFreedom): the heat-kernel rule is equivalent to the √π axiom; the S-step is independent of the other postulates`.

### Task C3: GaussianModes

**Files:** Create `FHQM/GaussianModes.lean`, `FHQMTest/GaussianModes.lean`.

**Consumes:** `mass_law_general`, `mModelC_spec`, `SStepNormalization`, `mass_law`.
**Produces:**
- `gaussVol (α : ℝ) (d : ℕ) : ℝ := ∫ v : EuclideanSpace ℝ (Fin d), Real.exp (-α * ‖v‖ ^ 2)`
- `gaussVol_eq {α} (hα : 0 < α) (d : ℕ) : gaussVol α d = (π / α) ^ ((d : ℝ) / 2)`
- `gaussVol_zero {α} (hα : 0 < α) : gaussVol α 0 = 1`; `gaussVol_one_two : gaussVol 1 2 = π`
- `gaussVol_succ {α} (hα : 0 < α) (d : ℕ) : gaussVol α (d + 1) = gaussVol α d * Real.sqrt (π / α)`
- `structure GaussianModes (α : ℝ) (m : ℚ × ℚ → ℝ) : Prop` — field `count : ∀ x ∈ Lam, ∀ d : ℕ, m (x + (0, (d : ℚ))) = m x * gaussVol α d` (docstring: new postulate, not in fhuft; `α = 1` canonical, see `CoherentStates`)
- `gaussianModes_iff {α} (hα : 0 < α) : GaussianModes α m ↔ ∀ x ∈ Lam, m (x + (0, 1)) = m x * Real.sqrt (π / α)`
- `canonicalModes_iff : GaussianModes 1 m ↔ SStepNormalization m`
- `mass_law_of_modes (h : LogAdditive m) (hg : GaussianModes 1 m) (hu : MinimalStep (nStep m)) : ∀ x ∈ Lam, m x = m 0 * phi ^ (x.1 : ℝ) * π ^ ((x.2 : ℝ) / 2)`
- `mass_law_of_modes_general {α} (hα : 0 < α) (h : LogAdditive m) (hg : GaussianModes α m) (hu : MinimalStep (nStep m)) : ∀ x ∈ Lam, m x = m 0 * phi ^ (x.1 : ℝ) * (π / α) ^ ((x.2 : ℝ) / 2)`
- `gaussianModes_consistent {α} (hα : 0 < α) : ∃ m, LogAdditive m ∧ MinimalStep (nStep m) ∧ GaussianModes α m`

- [ ] Test (all items; `gaussVol 1 0 = 1`; fermion instance; axioms guards on `gaussVol_eq`, `mass_law_of_modes`, `canonicalModes_iff`) → FAIL.
- [ ] Implement. Build + check PASS; commit `feat(GaussianModes): S as a count of Gaussian quadratures; √π step as a theorem`.

### Task C4: CoherentStates

**Files:** Create `FHQM/CoherentStates.lean`, `FHQMTest/CoherentStates.lean`.

**Consumes:** `gaussVol_one_two`.
**Produces:**
- `coh (z : ℂ) (n : ℕ) : ℂ := (Real.exp (-‖z‖ ^ 2 / 2) : ℂ) * z ^ n / (Real.sqrt (n.factorial : ℝ) : ℂ)`
- `coh_annihilation (z : ℂ) (n : ℕ) : (Real.sqrt ((n : ℝ) + 1) : ℂ) * coh z (n + 1) = z * coh z n`
- `coh_normalized (z : ℂ) : HasSum (fun n => ‖coh z n‖ ^ 2) 1`
- `vacuum_overlap_of_eigen {c : ℕ → ℂ} {z : ℂ} (heig : ∀ n, (Real.sqrt ((n : ℝ) + 1) : ℂ) * c (n + 1) = z * c n) (hnorm : HasSum (fun n => ‖c n‖ ^ 2) 1) : ‖c 0‖ ^ 2 = Real.exp (-‖z‖ ^ 2)`
- `coh_vacuum (z : ℂ) : ‖coh z 0‖ ^ 2 = Real.exp (-‖z‖ ^ 2)`
- `vacuum_phase_volume : ∫ z : ℂ, ‖coh z 0‖ ^ 2 = π`
- `vacuum_phase_volume_eq_gaussVol : ∫ z : ℂ, ‖coh z 0‖ ^ 2 = gaussVol 1 2`

- [ ] Test (all items; axioms guards on `vacuum_overlap_of_eigen`, `vacuum_phase_volume`) → FAIL.
- [ ] Implement. Build + check PASS; commit `feat(CoherentStates): Fock-space justification of α = 1; vacuum phase volume is π`.

### Task C5: Documentation

**Files:** Modify `docs/PAPER_MAP.md`, `README.md`, `FHQMTest/PaperMap.lean`.

- [ ] `PAPER_MAP`: add status «не выводится»; replace the row `def:S-scale, lem:theta, th:pi, приложение C — вне этапа A` by rows: `lem:theta`/`def:appC-theta` (Якоби/Пуассон, `d = 1`: доказано), `lem:appC-leading` (доказано с явным остатком, `d = 1`; универсальность по метрике — вне), `th:pi`/`th:appC-unique` («единственность» — не выводится: `heatStep_pi_iff`, `heatStep_consistent`, `sStep_not_determined`), new postulate rows (`GaussianModes`, `canonicalModes_iff`, `vacuum_overlap_of_eigen`, `vacuum_phase_volume`).
- [ ] `README`: section «Этап C: откуда π» — what is proved, the equivalence caveat, interpretation limits (spec §5), that the quadrature postulate is new (not from fhuft).
- [ ] Regenerate `#check` lines for new names in `FHQMTest/PaperMap.lean`; full build + check PASS; commit `docs: stage C — origin of π`; push.
