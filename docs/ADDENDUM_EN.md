# Addendum (December 2026) to "Notes on the Koide relation and the Brannen phase"

*Supplements `docs/NOTE_EN.md`, which is not changed. Only items not already in that note are
listed. Status labels: **[Lean]** machine-checked in this repository; **[numerical]**;
**[literature]** from a limited search. "Not found" is not a claim of novelty.*

## 1. Koide's relation as a singlet–doublet chiral symmetry **[Lean]**

Let `s = (1,1,1)/√3` and `K = 2|s⟩⟨s| − 1` (the reflection that fixes the singlet and reverses the
doublet). For `v = (√m_e, √m_μ, √m_τ)`,

`v·Kv = (2/3)(Σv)² − Σv²`,

so Koide's relation `Q = 2/3` is `v·Kv = 0`: equal weight on the singlet and on the doublet
(Foot's `45°`, hep-ph/9402242). We prove (`FHQM/KoideChiral.lean`):

* `chiral_balance` (any dimension): if `H` is symmetric, `KH = −HK` and `Hv = μv` with `μ ≠ 0`,
  then `v·Kv = 0`;
* `koide_of_chiral`: hence every non-zero mode of a real symmetric `3 × 3` matrix anticommuting with
  `K` satisfies Koide's relation exactly; the spectrum is `{λ, −λ, 0}`;
* `koideK_trace`: `Tr K = −1`. Since a balanced unit vector has `v·Kv = 0`, an orthonormal basis of
  balanced vectors would give `Tr K = 0`. **No-go:** no `3 × 3` symmetric matrix has all three
  eigenvectors satisfying Koide's relation;
* `koide_iff_variance_eq_mean_sq`: `Q = 2/3` iff the population standard deviation of the three
  `√m` equals their mean. Leptons: `σ/μ = 0.9999967` **[numerical]**.

The second partner mode (`−λ`) of the lepton triple has masses `≈ 45.2, 632.6, 1205.2` MeV in
the lepton scale, ratio `0.0375 : 0.525 : 1`, which matches no known triple. The simplest example
is the star graph (centre = singlet, two leaves = doublet), with eigenvalues `±√2` and centre
weight exactly `1/2`.

*Prior and related work.* The same mechanism, for Dirac `γ⁵`/`γ⁰`, is our own
`FHQM/KoideDirac.lean` (`anticommute_unbiased`). The Hermitian circulant with diagonal `√2` and
off-diagonal `e^{±iθ}` (diagonal and off-diagonal parts of equal norm), credited to Brannen, is
eq. (6) of Rivero and Gsponer, hep-ph/0505220. The equivalent "mean mass = 2 × (mean root)²" is in
a blog post by J. D. Cook. The catalogue arXiv:2610.28143 (S. Saad) writes `M_e = m_* K²` with `K`
positive Hermitian and imposes `tr K²/(tr K)² = 2/3`; we did not find there an involution, the
chiral statement or the no-go (sections 1–2.4 read in full, the rest from a summary).

*What this does not do.* It is a reformulation: it does not explain why a lepton mass operator
should anticommute with `K`, and it leaves the phase `δ` free.

**Resonance bound [numerical].** Read the singlet and the doublet as two levels coupled with
strength `g` and detuned by `Δ`; the singlet weight is `w = (1 + Δ/√(Δ² + g²))/2` and `Q = 1/(3w)`.
With `m_τ = 1776.93 ± 0.09` MeV, `Q = 0.66666446 ± 5.1·10⁻⁶`, hence `|Δ/g| < 2.6·10⁻⁵` (3σ).

## 2. The phase as a field: a fixed signature **[numerical]**

If only `δ` varies (in time or space) with `Q` and the scale fixed, the logarithmic sensitivities
are `∂ln m/∂δ = −51.49 (e), +4.655 (μ), −0.262 (τ)`: a change of the phase is almost entirely a
change of the electron mass. The ratio `R = d ln(m_τ/m_μ)/d ln(m_μ/m_e) = −0.0876` does not depend
on the scale. Taking the drift of `m_p/m_e` from Yb⁺/Cs clock comparisons,
`(−0.5 ± 1.6)·10⁻¹⁶` per year, and attributing it all to `δ` gives `|dδ/dt| < 3·10⁻¹⁸` per year.
The signature `R` itself cannot be tested now; nobody measures drifts of `m_μ` or `m_τ` at that
level. We did not find "the Brannen phase as a field at fixed `Q`" in the literature.

## 3. Neutrinos: one more number

Section 6 of the note gives Brannen's neutrino phase (`δ_e + π/12`) against JUNO (207 days) at
`3.2σ`. Combining JUNO's `Δm²₂₁ = (7.388 ± 0.078)·10⁻⁵ eV²` with NuFIT 6.0 `Δm²₃₁` gives
`r = Δm²₂₁/Δm²₃₁ = 0.02940 ± 0.00039` against the predicted `0.03084`: `3.7σ`. The phase predicts
`Δm²₂₁ = (7.74–7.75)·10⁻⁵ eV²`, depending on which `Δm²₃₁` is used. Plain `Q = 2/3` for neutrinos requires normal ordering with a negative
root for the lightest state: `m₁ = 0.000364` eV and `Σm_ν = 0.0592` eV. The inverted solution,
`Σm_ν = 0.102` eV, is excluded by DESI DR2 + CMB.

## 4. Negative results, with lists fixed in advance

* **A4/S4 models (literature).** In the models we looked at, Koide's relation needs extra
  assumptions, and none derives `2/9`.
* **`δ − 2/9` as a radiative correction.** With Koide's relation exact,
  `δ − 2/9 = −1.7512·10⁻⁷`. The only candidate in our list of simple QED-size forms near this
  value, `2α³`, is `1.4 %` off at `0.23 %` precision (about `6σ`).
* **Dirac operator on two triangles.** `D = [[0, B], [B†, 0]]` with `B` a Hermitian circulant
  reproduces `±√m`. Equal couplings give `Q = 1`, and one-way couplings give `Q ≈ 0.36–0.49`.
  `Q = 2/3` requires on-site² = 2 × hopping², the known Brannen condition.
* **Other triples.** Nine triples were fixed in advance: quarks at `M_Z`, light mesons and
  baryons, `W, Z, H`, and `φ, J/ψ, Υ`. None is within `0.005` of `2/3`, except `(c, b, t)` with
  mixed mass schemes, which is already known. With all quark masses at `M_Z`, `(c, b, t)` gives
  `0.722`.
* **Synchronisation.** Three Kuramoto oscillators with frequencies `∝ √m` or `∝ m` have locking
  thresholds `K_c` that match none of `{2/9, 1/3, 1/2, 2/3, 1, √2, 2}` to within `1 %`.

## 5. Reproducibility

```
python3 scripts/koide_chiral.py         # section 1
python3 scripts/koide_clocks.py         # section 1 (variance, resonance), section 4 (Kuramoto)
python3 scripts/brannen_phase_field.py  # section 2
python3 scripts/neutrino_koide.py       # section 3
python3 scripts/phase_deviation.py      # section 4
python3 scripts/dirac_triangles.py      # section 4
python3 scripts/koide_other_triples.py  # section 4 (masses from standard tables, quoted from memory)
lake build FHQM.KoideChiral FHQMTest.KoideChiral && bash scripts/check_forbidden.sh
```

Pre-registration of each item: `docs/PREDICTIONS.md`, records 105, 107–110, 112–115.
