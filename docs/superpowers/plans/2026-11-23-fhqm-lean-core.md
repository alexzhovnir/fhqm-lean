# FHQM Lean Core (stage A) Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Machine-checked Lean 4 + Mathlib formalization of the mathematical core of FHQM `core.tex`, with zero `sorry`, all physics postulates as explicit hypotheses, and paper errors recorded as formal counter-theorems.

**Architecture:** Library `FHQM` (one file per spec module, namespace `FHQM`), plus test library `FHQMTest` whose files restate every public theorem via `example`/`#check` and pin the axiom footprint with `#guard_msgs in #print axioms`. A test "fails" when it does not compile (unknown identifier, type mismatch, unexpected axioms/`sorryAx`).

**Tech Stack:** Lean `leanprover/lean4:v4.36.0`, Mathlib tag `v4.36.0`, Lake (`lakefile.toml`), GitHub Actions (`leanprover/lean-action@v1`).

**Spec:** `docs/superpowers/specs/2026-11-23-fhqm-lean-core-design.md` (read §4a and §6 before starting).

## Global Constraints

- No `sorry`, `admit`, user `axiom`, `native_decide` in final code. Temporary `sorry` during a task is fine; it must be gone before the task's commit.
- `#print axioms` of every public theorem ⊆ `{propext, Classical.choice, Quot.sound}`.
- Physics postulates appear only as hypotheses (structure/`Prop` defs) with a docstring stating what they mean physically and the `core.tex` label they come from.
- No hypothesis may directly state the conclusion it is used for (e.g. never assume `m (n+1,S) = φ * m (n,S)`; `u = φ` must be derived).
- If a planned statement is false, prove the true statement and add the discrepancy to spec §6 and `docs/PAPER_MAP.md`. Never weaken silently.
- Identifiers/docstrings in English (Mathlib style); `README.md`, `docs/PAPER_MAP.md` in Russian.
- Local build: `lake exe cache get && lake build` (session has access to `cache.mathlib.org`).

## Review Focus

- Half-integer points: every theorem quantified over `Lam` must hold for fermion points like `(1/2, 3/2)`, not only integer ones — tests include one fermion instance per module that touches `Lam`.
- Hidden tautology: a reviewer reading `mass_law`'s signature must find no hypothesis mentioning `goldenRatio` — test asserts the statement via `example` with hypotheses spelled out.
- Coercion traps (`ℤ → ℚ → ℝ`, `zpow` vs `rpow`): tests evaluate concrete instances (e.g. `q x = ((1:ℚ),(0:ℚ))`) so a wrong cast fails to elaborate.
- Counter-theorems must refute the paper's exact statement (same functionals `x₀+x₁`, `x₂+x₃`), not a variant.
- Axiom footprint: `#guard_msgs` on `#print axioms` for every headline theorem catches a stray `sorry` in a dependency.

---

### Task 0: Scaffold, toolchain, CI

**Files:**
- Create: `lean-toolchain`, `lakefile.toml`, `FHQM.lean`, `FHQM/Basic.lean`, `FHQMTest.lean`, `FHQMTest/Basic.lean`, `scripts/check_forbidden.sh`, `.github/workflows/lean.yml`, `.gitignore` (`.lake/`)

**Interfaces:**
- Produces: `FHQM.phi : ℝ := goldenRatio` (noncomputable abbrev, use Mathlib's golden ratio constant under whatever name v4.36.0 exports); lemmas `FHQM.phi_pos : 0 < phi`, `FHQM.one_lt_phi : 1 < phi`, `FHQM.phi_sq : phi ^ 2 = phi + 1` (thin wrappers over Mathlib).
- `lakefile.toml`: package `fhqm`, `require mathlib` from git `https://github.com/leanprover-community/mathlib4` rev `v4.36.0`; `lean_lib FHQM`, `lean_lib FHQMTest`; default target both.

- [ ] **Step 1:** Install elan (`curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none`), write `lean-toolchain` = `leanprover/lean4:v4.36.0`, `lakefile.toml`, run `lake update` → `lake-manifest.json` created; `lake exe cache get` → "Decompressing … unpacked".
- [ ] **Step 2: Failing test** `FHQMTest/Basic.lean`:
```lean
import FHQM.Basic
open FHQM
example : phi ^ 2 = phi + 1 := phi_sq
example : 1 < phi := one_lt_phi
/-- info: 'FHQM.phi_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms phi_sq
```
Run `lake build FHQMTest` → FAIL (unknown identifier). (Adjust the expected axiom list text only if Lean prints a subset, e.g. no axioms.)
- [ ] **Step 3:** Implement `FHQM/Basic.lean`; `FHQM.lean` imports all `FHQM/*`.
- [ ] **Step 4:** `lake build` → success, no warnings containing `sorry`.
- [ ] **Step 5:** `scripts/check_forbidden.sh`: exit 1 if `grep -rnE '\bsorry\b|\badmit\b|^\s*axiom\s|native_decide' FHQM FHQMTest` matches; run → exit 0. Workflow `lean.yml`: on push/PR, `leanprover/lean-action@v1` (build + cache), then `bash scripts/check_forbidden.sh`.
- [ ] **Step 6:** Commit `chore: Lean project scaffold, CI, forbidden-token check`; push.

---

### Task 1: Lattice (`L`, `Lam`, fermion coset)

**Files:** Create `FHQM/Lattice.lean`, `FHQMTest/Lattice.lean`

**Interfaces:**
- Produces:
  - `FHQM.parity : ℤ × ℤ →+ ZMod 2` (`p ↦ (p.1 - p.2 : ZMod 2)`), `FHQM.L : AddSubgroup (ℤ × ℤ) := parity.ker`
  - `FHQM.mem_L : p ∈ L ↔ Even (p.1 - p.2)`
  - `FHQM.L_index : L.index = 2`
  - `FHQM.sl2Act (T : Matrix.SpecialLinearGroup (Fin 2) ℤ) (p : ℤ × ℤ) : ℤ × ℤ` (T acting on column vector); `FHQM.sl2_mapsTo_L : p ∈ L → sl2Act T p ∈ L`
  - `FHQM.IsInt (x : ℚ) : Prop := ∃ k : ℤ, x = k`; `FHQM.IsHalfOdd (x : ℚ) : Prop := ∃ k : ℤ, x = k + 1/2`
  - `FHQM.Lam : AddSubgroup (ℚ × ℚ)` with `mem_Lam : p ∈ Lam ↔ IsInt (2 * p.1) ∧ IsInt (p.1 - p.2)`
  - `FHQM.Bos : Set (ℚ × ℚ) := {p | ∃ z ∈ L, p = ((z.1:ℚ), (z.2:ℚ))}`; `FHQM.Fer : Set (ℚ × ℚ) := {p | IsHalfOdd p.1 ∧ IsHalfOdd p.2}`
  - `FHQM.Bos_subset_Lam`, `FHQM.Fer_subset_Lam`, `FHQM.Fer_eq_shift : Fer = {p | ∃ n S : ℤ, p = (n + 1/2, S + 1/2)}`
  - Counter-theorem (spec §6.6): `FHQM.bos_union_fer_not_addClosed : ¬ ∀ x ∈ Bos ∪ Fer, ∀ y ∈ Bos ∪ Fer, x + y ∈ Bos ∪ Fer` (witness `(1/2,1/2)+(1/2,3/2) = (1,2)` odd).

- [ ] **Step 1: Failing test** — `example`s: `L_index`; `((1:ℤ),(3:ℤ)) ∈ L`; `((1:ℤ),(2:ℤ)) ∉ L`; `((1/2:ℚ),(3/2:ℚ)) ∈ Lam`; `((1/2:ℚ),(1:ℚ)) ∉ Lam`; `((1/2:ℚ),(3/2:ℚ)) ∈ Fer`; `bos_union_fer_not_addClosed`; `#guard_msgs in #print axioms L_index` and `bos_union_fer_not_addClosed`.
- [ ] **Step 2:** `lake build FHQMTest.Lattice` → FAIL (unknown identifiers).
- [ ] **Step 3:** Implement. `L_index` via `AddSubgroup.index_ker` + surjectivity of `parity`.
- [ ] **Step 4:** `lake build FHQMTest.Lattice && bash scripts/check_forbidden.sh` → PASS.
- [ ] **Step 5:** Commit `feat(Lattice): parity lattice L, group Lam, fermion coset`.

---

### Task 2: MassFunctional (log-additivity ⇒ exponential form)

**Files:** Create `FHQM/MassFunctional.lean`, `FHQMTest/MassFunctional.lean`

**Interfaces:**
- Consumes: `Lam`, `mem_Lam`.
- Produces:
  - `structure FHQM.LogAdditive (m : ℚ × ℚ → ℝ) : Prop` with fields `pos : ∀ x ∈ Lam, 0 < m x`, `add : ∀ x ∈ Lam, ∀ y ∈ Lam, m (x + y) * m 0 = m x * m y` (docstring: axiom `ax:hom`, restricted to the group `Lam` per spec §4a.2).
  - `FHQM.nStep (m) : ℝ := m (1,0) / m 0`, `FHQM.sStep (m) : ℝ := m (0,1) / m 0`.
  - `FHQM.exp_form (h : LogAdditive m) : ∀ x ∈ Lam, m x = m 0 * nStep m ^ (x.1 : ℝ) * sStep m ^ (x.2 : ℝ)` (`Real.rpow`).
  - `FHQM.exp_form_unique (h : LogAdditive m) {m₀ u w : ℝ} (hm₀ : 0 < m₀) (hu : 0 < u) (hw : 0 < w) (hrep : ∀ x ∈ Lam, m x = m₀ * u ^ (x.1:ℝ) * w ^ (x.2:ℝ)) : m₀ = m 0 ∧ u = nStep m ∧ w = sStep m`.
- Approach hint: `Lam` is generated by `(1,0)` and `(1/2,1/2)`; derive the value on the half-generator via `m(h)^2 = m(2h) m 0`, i.e. a positive square root — rpow handles this.

- [ ] **Step 1: Failing test** — `example (h : LogAdditive m) : m (1/2, 3/2) = m 0 * nStep m ^ (1/2:ℝ) * sStep m ^ (3/2:ℝ)` proved by `exp_form` + `mem_Lam` + `norm_num`; `example` instantiating `exp_form_unique` with `m x := 5 * 2 ^ (x.1:ℝ) * 7 ^ (x.2:ℝ)` and concluding `nStep m = 2`; `#guard_msgs` axioms for `exp_form`.
- [ ] **Step 2:** build → FAIL.
- [ ] **Step 3:** Implement.
- [ ] **Step 4:** build + forbidden check → PASS.
- [ ] **Step 5:** Commit `feat(MassFunctional): exponential form on Lam and uniqueness`.

---

### Task 3: Hyperbolic (minimal entropy ⇒ trace 3, λ₊ = φ²)

**Files:** Create `FHQM/Hyperbolic.lean`, `FHQMTest/Hyperbolic.lean`

**Interfaces:**
- Consumes: `phi`, `phi_sq`.
- Produces:
  - `abbrev FHQM.SL2Z := Matrix.SpecialLinearGroup (Fin 2) ℤ`; `FHQM.tr (M : SL2Z) : ℤ := M.1 0 0 + M.1 1 1`
  - `FHQM.IsHyperbolic (M : SL2Z) : Prop := 2 < |tr M|`; `FHQM.three_le_abs_tr : IsHyperbolic M → 3 ≤ |tr M|`
  - `FHQM.lamPlus (t : ℝ) : ℝ := (t + Real.sqrt (t^2 - 4)) / 2`; `FHQM.lamPlus_strictMonoOn : StrictMonoOn lamPlus (Set.Ici 2)`
  - `FHQM.lam (M : SL2Z) : ℝ := lamPlus |(tr M : ℝ)|` (spectral radius); `FHQM.lam_eigen : IsHyperbolic M → lam M ^ 2 - |(tr M:ℝ)| * lam M + 1 = 0`
  - `FHQM.MinimalEntropy (M : SL2Z) : Prop := IsHyperbolic M ∧ ∀ M', IsHyperbolic M' → lam M ≤ lam M'`
  - `FHQM.M0 : SL2Z := ⟨!![2,1;1,1], by decide⟩`; `FHQM.M0_minimal : MinimalEntropy M0`
  - `FHQM.minimal_iff_abs_tr_three : MinimalEntropy M ↔ |tr M| = 3`
  - `FHQM.lamPlus_three : lamPlus 3 = phi ^ 2`; `FHQM.lam_of_minimal : MinimalEntropy M → lam M = phi ^ 2`
  - `FHQM.M0_eigenvector : (M0.1.map (Int.cast : ℤ → ℝ)).mulVec ![phi, 1] = phi ^ 2 • ![phi, 1]`
- Out of scope (spec §5.3): conjugacy-class finiteness.

- [ ] **Step 1: Failing test** — `example : IsHyperbolic M0`; `example : lam M0 = phi ^ 2`; `example (M) (h : MinimalEntropy M) : |tr M| = 3`; `example : ¬ IsHyperbolic ⟨!![1,1;0,1], by decide⟩`; axioms guard for `lam_of_minimal`.
- [ ] **Step 2:** build → FAIL.
- [ ] **Step 3:** Implement. `lamPlus 3 = (3+√5)/2 = φ²` via `phi_sq` and Mathlib's `φ = (1+√5)/2`.
- [ ] **Step 4:** build + forbidden check → PASS.
- [ ] **Step 5:** Commit `feat(Hyperbolic): minimal-entropy hyperbolic SL(2,Z) has λ₊ = φ²`.

---

### Task 4: GoldenUnits (minimal unit > 1 of ℤ[φ] is φ)

**Files:** Create `FHQM/GoldenUnits.lean`, `FHQMTest/GoldenUnits.lean`

**Interfaces:**
- Consumes: `phi`, `lam`, `MinimalEntropy`, `lam_of_minimal`.
- Produces:
  - `FHQM.InZAdj (θ x : ℝ) : Prop := ∃ a b : ℤ, x = a + b * θ` (elements of ℤ[θ] for quadratic θ)
  - `FHQM.IsUnitIn (θ x : ℝ) : Prop := InZAdj θ x ∧ ∃ y, InZAdj θ y ∧ x * y = 1`
  - `FHQM.inZAdj_phi_sq_iff : InZAdj (phi^2) x ↔ InZAdj phi x`
  - `FHQM.phi_isUnit : IsUnitIn phi phi`
  - `FHQM.phi_le_of_unit : IsUnitIn phi ε → 1 < ε → phi ≤ ε`
  - `FHQM.unit_pos_eq_zpow : IsUnitIn phi ε → 0 < ε → ∃ k : ℤ, ε = phi ^ k`
  - Postulates (docstrings cite `lem:units` — no proof in paper — and `subsec:min-step`):
    - `FHQM.HyperbolicCompatible (u : ℝ) : Prop := ∃ M, MinimalEntropy M ∧ IsUnitIn (lam M) u`
    - `FHQM.MinimalStep (u : ℝ) : Prop := ∃ M, MinimalEntropy M ∧ IsUnitIn (lam M) u ∧ 1 < u ∧ ∀ ε, IsUnitIn (lam M) ε → 1 < ε → u ≤ ε`
  - `FHQM.eq_phi_of_minimalStep : MinimalStep u → u = phi`
- Approach hint for `phi_le_of_unit`: norm `N(a+bφ) = a² + ab − b² = ±1`; for a unit `ε > 1` its conjugate `ε' = ±1/ε` lies in `(−1,1)`, so `ε − ε' = b√5 > 0` and `ε + ε' = 2a + b > 0`, which yields `b ≥ 1` and `a ≥ 0`, hence `ε = a + bφ ≥ φ`. `unit_pos_eq_zpow`: divide by `φ` repeatedly using `phi_le_of_unit` (strong induction on `⌊log_φ ε⌋`).

- [ ] **Step 1: Failing test** — `example : IsUnitIn phi (phi^2)`; `example : ¬ IsUnitIn phi 2`; `example (u) (h : MinimalStep u) : u = phi := eq_phi_of_minimalStep h`; `example : MinimalStep phi`; axioms guard for `eq_phi_of_minimalStep`.
- [ ] **Step 2:** build → FAIL.
- [ ] **Step 3:** Implement.
- [ ] **Step 4:** build + forbidden check → PASS.
- [ ] **Step 5:** Commit `feat(GoldenUnits): φ is the minimal unit > 1; minimal step forces u = φ`.

---

### Task 5: E8 (variant a: true statements + counter-theorems)

**Files:** Create `FHQM/E8.lean`, `FHQMTest/E8.lean`

**Interfaces:**
- Consumes: `L`, `mem_L`, `IsInt`, `IsHalfOdd`.
- Produces (vectors `Fin 8 → ℚ`, indices 0-based: paper's `x₁…x₈` = `x 0 … x 7`):
  - `FHQM.D8 : AddSubgroup (Fin 8 → ℚ)` — all `IsInt`, `Even` integer sum.
  - `FHQM.E8 : AddSubgroup (Fin 8 → ℚ)` — (all `IsInt` ∨ all `IsHalfOdd`) ∧ sum is an even integer; `FHQM.D8_le_E8`.
  - `FHQM.f, FHQM.g : (Fin 8 → ℚ) →+ ℚ` (`x 0 + x 1`, `x 2 + x 3`); `FHQM.q (x) : ℚ × ℚ := (f x, g x)`
  - `FHQM.f_primitive : ∃ x ∈ E8, f x = 1` (witness `Pi.single 0 1 + Pi.single 2 1`); `FHQM.g_primitive` likewise.
  - `FHQM.paper_primitive_witness_wrong : f (Pi.single 0 1 - Pi.single 1 1) = 0` (spec §6.1)
  - `FHQM.q_D8 : q '' D8 = Bos` (spec §6.4 true part; `Bos` from Task 1)
  - `FHQM.q_E8_integral : ∀ x ∈ E8, IsInt (q x).1 ∧ IsInt (q x).2` (spec §6.2)
  - `FHQM.q_E8_eq : q '' E8 = {p | IsInt p.1 ∧ IsInt p.2}` (spec §6.3, witness `![1/2,1/2,1/2,-1/2,1/2,-1/2,-1/2,-1/2]`)
  - `FHQM.q_E8_disjoint_Fer : Disjoint (q '' E8) Fer`
  - `FHQM.paper_shift_not_mem : ![1/2,1/2,0,0,0,0,0,0] ∉ E8 ∧ q ![1/2,1/2,0,0,0,0,0,0] = (1, 0)` (spec §6.4)

- [ ] **Step 1: Failing test** — `example`s for each produced theorem plus concrete: `q ![1/2,1/2,1/2,-1/2,1/2,-1/2,-1/2,-1/2] = (1,0)`; `example : ((1:ℚ),(0:ℚ)) ∈ q '' E8 ∧ ((1:ℚ),(0:ℚ)) ∉ q '' D8`; axioms guards for `q_E8_eq`, `q_D8`.
- [ ] **Step 2:** build → FAIL.
- [ ] **Step 3:** Implement (closure proofs of `E8` under add/neg are the bulk; split mixed int+halfodd case).
- [ ] **Step 4:** build + forbidden check → PASS.
- [ ] **Step 5:** Commit `feat(E8): D8 → L index 2; E8 → ℤ² (paper claims refuted formally)`.

---

### Task 6: E8Alt (variant b)

**Files:** Create `FHQM/E8Alt.lean`, `FHQMTest/E8Alt.lean`

**Interfaces:**
- Consumes: `E8`, `D8`, `Bos`, `IsInt`.
- Produces: `FHQM.f', FHQM.g'` (`x 0 + x 1`, `x 0 - x 1`), `FHQM.qAlt`;
  `FHQM.qAlt_D8 : qAlt '' D8 = Bos`;
  `FHQM.qAlt_halfE8 : qAlt '' {x | x ∈ E8 ∧ x ∉ D8} = {p | ∃ z : ℤ × ℤ, z ∉ L ∧ p = (z.1, z.2)}`;
  `FHQM.qAlt_E8 : qAlt '' E8 = {p | IsInt p.1 ∧ IsInt p.2}`.
  Module docstring: "isolated fact for discussion; does not replace the fermion sector (spec §4a.3)".

- [ ] **Step 1: Failing test** — `example`s of the three theorems; concrete `qAlt ![1/2,1/2,1/2,1/2,1/2,1/2,1/2,1/2] = (1,0)` with `(1,0)` odd; axioms guard `qAlt_halfE8`.
- [ ] **Step 2:** build → FAIL. **Step 3:** implement. **Step 4:** build + check → PASS.
- [ ] **Step 5:** Commit `feat(E8Alt): alternative functionals give index 2 on all of E8`.

---

### Task 7: Gauge (sectors, invariants R_ij, calibration, scheme change)

**Files:** Create `FHQM/Gauge.lean`, `FHQMTest/Gauge.lean`

**Interfaces:**
- Consumes: `phi`, `L`, `SL2Z`, `sl2Act`.
- Produces (fixed scale μ; μ-dependence is out of scope):
  - `structure FHQM.SectorModel (ι σ : Type*)` fields `n S : ι → ℚ`, `sector : ι → σ`, `logm0 : ℝ`, `C : σ → ℝ`
  - `FHQM.SectorModel.logMass (M) (i : ι) : ℝ := M.logm0 + M.n i * Real.log phi + M.S i / 2 * Real.log Real.pi + M.C (M.sector i)`
  - `FHQM.residual (logm : ι → ℝ) (n S : ι → ℚ) (i j : ι) : ℝ := (logm i - logm j) - ((n i - n j) * Real.log phi + (S i - S j) / 2 * Real.log Real.pi)`
  - `FHQM.residual_same_sector : M.sector i = M.sector j → residual M.logMass M.n M.S i j = 0`
  - `FHQM.residual_cross : residual M.logMass M.n M.S i j = M.C (M.sector i) - M.C (M.sector j)`
  - `FHQM.residual_cocycle : residual l n S i j + residual l n S j k + residual l n S k i = 0`
  - `FHQM.SectorModel.shiftRef (M) (nr Sr : ℚ)` — `n ↦ n - nr`, `S ↦ S - Sr`, `logm0 ↦ logm0 + nr*log φ + Sr/2*log π`; `FHQM.shiftRef_logMass : (M.shiftRef nr Sr).logMass = M.logMass`
  - `FHQM.scheme_change (δ : ℝ) (δσ : σ → ℝ) : ∃ M', M'.n = M.n ∧ M'.S = M.S ∧ ∀ i, M'.logMass i = M.logMass i + δ + δσ (M.sector i)`
  - Calibration: `FHQM.calib_unique (σ0) (r0 : ι) (hr0 : M.sector r0 = σ0) (hC : M.C σ0 = 0) : M.logm0 = M.logMass r0 - M.n r0 * Real.log phi - M.S r0 / 2 * Real.log Real.pi`; `FHQM.calib_C (r) : M.C (M.sector r) = M.logMass r - M.logm0 - M.n r * Real.log phi - M.S r / 2 * Real.log Real.pi`
  - `FHQM.refs_consistent_iff (logm : ι → ℝ) (r r' : ι)` : the two `calib_C`-style formulas for `C` agree ↔ `residual logm n S r r' = 0`
  - Counter-theorem (spec §5.7): `FHQM.sl2_not_absorbable : ∃ (T : SL2Z) (M : SectorModel (Fin 2) Unit), ¬ ∃ logm0' C', ∀ i, (SectorModel.mk (fun i => (sl2Act T (n_i,S_i)).1) … logm0' C').logMass i = M.logMass i` — with `T = !![0,-1;1,0]`, particles `(0,0)` and `(1,1)`; state with integer-valued `n S` lifted to `ℚ` (implementer chooses the cleanest phrasing, keeping exactly this content). Uses `Real.log phi ≠ 0`.
  - Positive version: `FHQM.sl2_absorbable_iff` is **not** required; record in `PAPER_MAP` that `th:gauge-equiv` holds for the translation part only.

- [ ] **Step 1: Failing test** — `example`s for each; concrete model `ι = Fin 3`, two sectors, check `residual_cross` value; `example : (M.shiftRef (1/2) (1/2)).logMass 0 = M.logMass 0` (fermion shift); axioms guards for `residual_cross`, `sl2_not_absorbable`.
- [ ] **Step 2:** build → FAIL. **Step 3:** implement. **Step 4:** build + check → PASS.
- [ ] **Step 5:** Commit `feat(Gauge): invariants R_ij, calibration, scheme change; SL(2,Z) absorption refuted`.

---

### Task 8: Uniqueness + MainTheorem

**Files:** Create `FHQM/Uniqueness.lean`, `FHQM/MainTheorem.lean`, `FHQMTest/MainTheorem.lean`

**Interfaces:**
- Consumes: `LogAdditive`, `exp_form`, `nStep`, `sStep`, `MinimalStep`, `eq_phi_of_minimalStep`, `Bos`, `Fer`.
- Produces:
  - `structure FHQM.SStepNormalization (m : ℚ × ℚ → ℝ) : Prop` field `step : ∀ x ∈ Lam, m (x + (0,1)) = m x * Real.sqrt Real.pi` (docstring: `ax:sstep`; derivation from heat kernel is stage C).
  - `FHQM.sStep_eq (h : LogAdditive m) (hs : SStepNormalization m) : sStep m = Real.sqrt Real.pi`
  - `FHQM.mass_law (h : LogAdditive m) (hs : SStepNormalization m) (hu : MinimalStep (nStep m)) : ∀ x ∈ Lam, m x = m 0 * phi ^ (x.1 : ℝ) * Real.pi ^ ((x.2 : ℝ) / 2)`
  - `FHQM.mass_law_bos`, `FHQM.mass_law_fer` — restrictions to `Bos`, `Fer`.
  - `FHQM.mass_law_unique (h h' …) : ∀ x ∈ Lam, m x / m' x = m 0 / m' 0`
  - Docstring of `mass_law` lists every postulate with its `core.tex` label.

- [ ] **Step 1: Failing test** — the three theorem `example`s with hypotheses spelled out (Review Focus: no `phi` in hypotheses); fermion instance `m (1/2, 1/2) = m 0 * phi ^ (1/2:ℝ) * Real.pi ^ (1/4:ℝ)`; consistency check that the hypotheses are satisfiable: `example : ∃ m, LogAdditive m ∧ SStepNormalization m ∧ MinimalStep (nStep m)` (witness `m x = phi ^ (x.1:ℝ) * π ^ (x.2/2:ℝ)`); `#guard_msgs` axioms for `mass_law`, `mass_law_unique`.
- [ ] **Step 2:** build → FAIL. **Step 3:** implement. **Step 4:** full `lake build` + check → PASS.
- [ ] **Step 5:** Commit `feat(MainTheorem): mass quantization law from explicit postulates`.

---

### Task 9: Documentation — PAPER_MAP and README

**Files:** Create `docs/PAPER_MAP.md`; Modify `README.md`; Modify spec §6 if new discrepancies were found.

- [ ] **Step 1:** `PAPER_MAP.md` (рус.): table with columns «Утверждение core.tex (label)» | «Lean-имя» | «Статус» (доказано / постулат / ложно → исправлено / вне этапа A). Must cover every `\begin{axiom|theorem|lemma|proposition|corollary}` in `core.tex` sections 1–6 and `sec:invariants-calib`, `sec:symmetry-group`, `subsec:min-step` (get list: `git -C ../fhuft show 53bb0de1:1PAPERS/FHQM/core/core.tex | grep -n 'begin{\(axiom\|theorem\|lemma\|proposition\|corollary\)}'`).
- [ ] **Step 2:** Verify every Lean name in the table exists: generate `FHQMTest/PaperMap.lean` with `#check FHQM.<name>` for each row; `lake build FHQMTest.PaperMap` → PASS.
- [ ] **Step 3:** `README.md` (рус.): what is proven, postulate list, discrepancy list, build instructions, CI badge.
- [ ] **Step 4:** Full `lake build && bash scripts/check_forbidden.sh` → PASS; push; CI green.
- [ ] **Step 5:** Commit `docs: paper ↔ Lean map, README`.
