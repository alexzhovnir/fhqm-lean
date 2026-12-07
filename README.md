# fhqm-lean

Machine-checked mathematics around two questions about particle masses, in Lean 4 with Mathlib,
together with the numerical scripts and a pre-registered record of every hypothesis tested.

1. **The Koide relation and the Brannen phase** of the charged leptons — a geometric and
   kinematic reading, a rigidity statement, the incompatibility of the two simple fractions, and a
   long list of negative results. This is the subject of the paper below.
2. **The algebraic core of the FHQM mass law** `m(n, S) = m₀ · φⁿ · π^{S/2}` — a formalisation of
   the postulates of an earlier manuscript, which found where the manuscript's statements fail
   and where its constant `π` is a normalisation rather than a consequence.

Nothing in this repository derives a particle mass from first principles, and nothing claims to.
Everything called a theorem is proved in full: no `sorry`, no added axioms, no `native_decide`.
Physical assumptions appear as explicit hypotheses in the signatures of the theorems; the one
exception is the later part of `FHQM/KoideCompton.lean`, whose statements are arithmetic and
algebra on closed forms obtained by computer algebra or numerically, as its docstrings say.

## The paper

**The Koide relation as a figure of Compton kinematics: a geometric reading, a rigidity statement,
and machine-checked identities** — draft, November 2026.

* PDF: [`docs/paper/koide_note.pdf`](docs/paper/koide_note.pdf)
* Source: [`docs/PAPER_EN.md`](docs/PAPER_EN.md) (Markdown), [`docs/paper/koide_note.tex`](docs/paper/koide_note.tex)
* Build: `bash scripts/build_paper.sh`

Summary of what the paper states (each claim is marked there as known, ours, or an observation):

* The charged-lepton masses satisfy `Q = 2/3` and `δ = 2/9` rad to about `10⁻⁵`. **Neither number
  is derived.**
* The three `√m_k` are the Lorentz products of the three vertices of an ideal triangle of the
  hyperbolic plane with one line. Koide's relation is the distance of the line from the centre,
  `ln(1 + √2)`; the phase is its direction.
* This figure is the kinematic diagram of Compton scattering of a photon whose energy equals the
  electron's rest energy. A right angle in the rest frame is a third of a turn about the centre of
  mass for three generations only.
* Each mass is a product of two shares, one for each end of the line; Koide's relation is the
  statement that the two shares are uncorrelated.
* The ideal configuration has a massless electron. Among the one-parameter deformations tested,
  only a rigid turn gives the electron its mass without spoiling Koide's relation.
* The two fractions cannot both be exact: together they give `m_μ/m_e = 206.7703160` against the
  measured `206.7682830 ± 0.0000045`. The three ways out predict `m_τ = 1776.9690`, `1776.9670`
  and `1776.9665` MeV; the present error is `0.09` MeV.
* About a hundred candidate origins for the phase, each fixed before it was computed, failed.
  Control experiments show how often such a search succeeds by chance.

A longer technical note with further material (a no-go statement, a chance estimate, neutrinos,
radiative corrections) is [`docs/NOTE_EN.md`](docs/NOTE_EN.md).

An addendum written after the paper was circulated, and revised after an independent audit,
[`docs/AMPLITUDE_RING_EN.md`](docs/AMPLITUDE_RING_EN.md), looks at the tree-level Compton
amplitude at the same kinematic point. Restricted to three photon directions, with the forward
amplitude as the on-site term and the means over symmetry types read as `√m`, it gives the ideal
configuration (`0`, `3 − √3`, `3 + √3`: `Q = 2/3`, phase `π/12`): at any energy the two non-zero
centres are in the ratio `(√s + m)/(√s − m)`, with Koide's number `(1 + m²/s)/2`, and the third
is proportional to `s − 3m²`. This is
one real condition met at an energy fixed beforehand, plus discrete choices — not a derivation,
and the vanishing number is a mean of two levels, not a massless state. Several natural
deformations (an anomalous magnetic moment, a second-order "echo") move the result along the
tangent to Koide's circle and miss the lepton point by `5·10⁻⁴`. At that point the scattering
operator between two directions is defective (an exceptional point): it has a single
self-reproducing internal state, on which the ideal ring is built, and a small correction moves
it by its square root — with the electron's anomalous moment `α/2π` by `0.034` rad, the order of
the missing `0.0396` rad, though not equal to it. The measured phase is still not derived. A later review of the whole line (section 0 of the
addendum) concludes that the bridge from these amplitudes to masses is not built: on all
directions, where the spectrum has a physical meaning, there is no Koide triple, and `γe → γe`
has no pole but the electron. The rigorous part is a statement about scattering: a defective
spin–polarisation transfer operator along `ε·tan(θ/2) = 1`. At `ε = 1` and a right angle this
is proved in Lean from the Feynman rules themselves (`FHQM/ComptonExact.lean`).

**Found after the paper was circulated** (literature review of December 2026; details and
references in section 6 of the addendum): the ideal circulant with the phase `π/12` and one
vanishing eigenvalue is Brannen's (arXiv:1006.3114); the angle by which the leptons are turned
away from it is Koide's `ε = 2.2676°` (arXiv:0706.2534); the incompatibility of the two exact
fractions, with the same two values of the τ mass, was stated by Żenczykowski
(arXiv:1210.4125). The paper does not cite these three; it should.

## The FHQM core

`FHQM.mass_law` proves that log-additivity on the lattice `Λ = ℤ² ∪ ((½,½) + ℤ²)`, a
normalisation of the step in `S`, and a minimal-step principle give
`m(x) = m(0) · φ^{x₁} · π^{x₂/2}`, uniquely up to `m(0)` (`mass_law_unique`), and that the
postulates are consistent (`postulates_consistent`). The value `φ` is derived (minimal entropy of
a hyperbolic element of `SL(2,ℤ)` gives trace `3`, hence `λ₊ = φ²`, hence the minimal unit of
`ℤ[φ]` above `1`), not postulated.

The formalisation also records, as theorems with counterexamples or exact criteria, nine places
where statements of the source manuscript do not hold as written, and shows that the factor `π`
is not fixed by the heat-kernel argument or by the other postulates: it is a choice of
normalisation of the Gaussian quadratures (`heatStep_iff`, `mass_law_general`,
`vacuum_overlap_real_quadratures`).

A separate module, `FHQM/E8Ising.lean`, formalises the algebraic part of Zamolodchikov's `E₈`
mass spectrum of the critical Ising model in a magnetic field: the masses are the eigenvector of
the `E₈` Dynkin graph with eigenvalue `2 cos(π/30)`, unique up to scale, with `m₂/m₁ = φ`.

## Reproducing

```bash
# Lean v4.36.0 via elan, Mathlib v4.36.0
lake exe cache get
lake build                          # about 18,500 jobs
bash scripts/check_forbidden.sh     # no sorry / admit / axiom / native_decide

python3 scripts/koide_bridges.py    # prints every number quoted in the paper
python3 scripts/koide_chance.py     # the chance estimate of the technical note
bash scripts/build_paper.sh         # figures and PDF (needs pandoc and Playwright's Chromium)
```

Each Lean module `FHQM/<Name>.lean` has a test file `FHQMTest/<Name>.lean` that restates its
theorems and prints the axioms they depend on.

## How the search was run

* A hypothesis, its tolerance and the expected outcome were written to
  [`docs/PREDICTIONS.md`](docs/PREDICTIONS.md) (in Russian) and committed **before** the
  computation; the commit history shows the order.
* Failed checks are kept. "Not found" means not found in a limited search; it is never a claim of
  novelty.
* A numerical agreement is not called a result unless it survives a control: the same procedure
  applied to random targets.

## Repository map

| path | content |
|---|---|
| `FHQM/`, `FHQMTest/` | Lean sources and tests |
| `scripts/` | numerical checks; `koide_bridges.py` is the main one; `compton_ring_symbolic.py` and `compton_groups_exact.py` check the closed forms of the addendum exactly |
| `docs/paper/` | the paper: PDF, LaTeX source, figures |
| `docs/PAPER_EN.md`, `docs/NOTE_EN.md` | paper source and the longer technical note |
| `docs/AMPLITUDE_RING_EN.md` | addendum: the ideal ring from the tree-level Compton amplitude |
| `docs/PREDICTIONS.md` | the pre-registration log (in Russian) |
| `docs/figures/` | figures for later sections of the main script; not part of the paper |
| `tools/` | a small formula checker |

The day-by-day working log of the search is in Russian and lives in the branch `working-notes`;
the paper does not depend on it.

## Citing

See [`CITATION.cff`](CITATION.cff).
