# Notes on the Koide relation and the Brannen phase

*A no-go statement, a chance estimate, and machine-checked identities*

Oleksandr Zhovnirovych — November 2026 — repository: <https://github.com/alexzhovnir/fhqm-lean>

## 1. Summary

The charged-lepton pole masses satisfy two simple relations at the level of `10⁻⁵`: Koide's ratio
`Q = 2/3` and Brannen's phase `δ = 2/9` rad. **We do not derive either number.** This note collects
what a search for a mechanism left behind that we believe survives criticism:

1. an exact `2/9` rad cannot come from any mechanism in which the square roots of the masses are
   roots of a polynomial with algebraic coefficients (conditional on Lindemann–Weierstrass);
2. an estimate of how often two such coincidences occur by chance for a fixed family of formulas;
3. a common form of Koide's relation and Alikhanov's neutrino relation;
4. a remark on radiative stability of the phase;
5. the τ-mass values that would discriminate between ways of making both relations exact.

All exact statements are formalised in Lean 4 with Mathlib; all numbers are reproduced by two
scripts (section 9). Section 8 lists what is not claimed and what is already in the literature.

## 2. Setup

Brannen's parametrisation: `√m_k = a (1 + r cos(δ + 2πk/3))`, `k = 0, 1, 2`. Then
`Q = Σm / (Σ√m)² = (1 + r²/2)/3`, so `Q = 2/3` is `r = √2`. With
`m_e = 0.51099895`, `m_μ = 105.6583755`, `m_τ = 1776.93 ± 0.09` MeV:

| quantity | value | simple value | difference (absolute) |
|---|---|---|---|
| `Q` | `0.6666645` | `2/3` | `−2.2·10⁻⁶` (`1σ = 5.1·10⁻⁶`, i.e. `−0.4σ`) |
| `δ` | `0.2222248 ± 0.0000063` | `2/9` | `+0.4σ` |

Both uncertainties come from `m_τ`. For running masses the relations fail (`Q = 0.66782`,
`δ = 0.22113` at `M_Z`); this is Sumino's well-known puzzle for `Q`, and it applies to `δ` equally.

## 3. Why an exact 2/9 rad is hard

**Statement.** For `r = √2` the three numbers `x_k = 1 + √2 cos(δ + 2πk/3)` are the roots of
`t³ − 3t² + (3/2)t − e₃ = 0` with `e₃ = (√2 cos 3δ − 1)/2`. The coefficient `3` is the normalisation, `3/2` is Koide's
relation; the phase enters only through `cos 3δ`. For `δ = 2/9` this is `cos(2/3)`, which is
transcendental by the Lindemann–Weierstrass theorem. Hence `e₃` is transcendental and at least
one `x_k` is transcendental.

**Consequence.** No mechanism in which the `√m_k` (in units of their mean) are roots of a
polynomial with rational or algebraic coefficients — a polynomial potential or superpotential
with such couplings, a finite flavour group with all couplings algebraic — can give
`δ = 2/9` exactly. It can only approximate it. (The argument does not use `r = √2`: any algebraic
`r` gives the same conclusion.) Likewise `e^{2i/9}` is not a root of unity, so the
phase is not a character of a finite group.

Lean: `lepton_cubic`, `lepton_product_transcendental`, `lepton_root_transcendental`
(`FHQM/KoideAlgebraic.lean`), `rational_radian_infinite_order` (`FHQM/KoideExtremal.lean`).
Mathlib does not contain Lindemann–Weierstrass, so the transcendence of `cos(2/3)` enters as an
explicit hypothesis of the theorems, not as an axiom.

**The "one radian" form of the problem.** We found several elementary expressions that produce the
rational number `2/9` (or `2/3 = 3δ`): the harmonic sum `Σ(1 − cos nΔ)/n²` at `Δ = 2π/3` divided by
`π²` (as in arXiv:2605.10245), the zero-point energy difference between one field on a thrice-wound
circle and three fields on single circles, `(1/3 − 3) ζ(−1) = 2/9` in units of `ħc/R`, the squared
radius of Koide's circle in a triangle of unit height, the area `∫₀¹(1 − s²) ds = 2/3`. In every
case the rational number is a dimensionless *shape factor*, and to read it as a phase in radians
one further product (action/ħ, time × c/R, coupling²/stiffness) must be set equal to one. The data
fix that product to `1.000012 ± 0.000028`. Natural periods give multiples of `π` instead, and
algebra cannot give it at all by the statement above. We regard these expressions as restatements
of one open question — why exactly one radian — not as independent evidence.

## 4. How likely are two such coincidences by chance?

The procedure was written down and committed before the computation (`docs/PREDICTIONS.md`,
section 11), but with the lepton coincidences already known: the family is built around them.
Thresholds declared in advance: above `10⁻²` chance is plausible, below `10⁻⁴` unlikely.

* Level 1: the ten ratios `R = Σm^p / (Σm^q)^{p/q}`, `p > q`, exponents in
  `{1/4, 1/3, 1/2, 1, 2}`; targets: fractions with denominator `≤ 12`; tolerance `7·10⁻⁶` (absolute; about `1.4σ` of
  the lepton value, which makes `P₁` slightly too large). `P₁` is the fraction of triples for which
  at least one formula hits at least one target.
* Level 2: Brannen's phase of the triple; targets: fractions with denominator `≤ 12` in radians,
  in units of `π`, and in turns; tolerance `6.3·10⁻⁶`.
* Ensemble: three masses uniform in the logarithm, largest/smallest between `10` and `10⁵`,
  `4·10⁵` triples.

| family | `P₁` | `P₂` | `P₁·P₂` |
|---|---|---|---|
| base (10 formulas, denominators `≤ 12`) | `5.9·10⁻³` | `6.0·10⁻⁴` | `3.5·10⁻⁶` |
| 3 formulas (exponents `1/2, 1, 2`) | `1.9·10⁻³` | `6.0·10⁻⁴` | `1.2·10⁻⁶` |
| 36 formulas (nine exponents, `1/6 … 3`) | `1.8·10⁻²` | `6.0·10⁻⁴` | `1.1·10⁻⁵` |
| denominators `≤ 8` | `2.9·10⁻³` | `2.3·10⁻⁴` | `6.6·10⁻⁷` |
| denominators `≤ 16` | `1.0·10⁻²` | `1.0·10⁻³` | `1.0·10⁻⁵` |

Caveats, stated plainly. (i) The number refers to this family only; how many formulas have been
tried on lepton masses in forty years is unknown, and a few thousand independent trials would
remove the significance. (ii) The two levels are multiplied as if independent. (iii) Brannen's
parametrisation was itself found after Koide's relation, so level 2 is partly a posteriori.
(iv) The log-uniform ensemble is a choice. (v) In the row "denominators `≤ 8`" the value `2/9` is
not among the targets; the row is kept because it was in the pre-registered list. (vi) Quark
triples cannot serve as a control: their mass uncertainties are at the percent level.

## 5. A common form of the Koide and Alikhanov relations

Alikhanov (arXiv:2601.18781, 2610.06738) proposed
`(√Δm²₃₁ + √Δm²₂₁)/(√Δm²₃₁ − √Δm²₂₁) = √2`; with the 207-day JUNO data we recompute the left-hand
side as `1.4143 ± 0.0037`. Strumia (arXiv:2610.10696) writes both relations as
`Q_N = (N + 1)/(2N)` and gives textures. Those results are theirs.

What we add is one geometric statement. Let `u(ν) = 1 + e cos ν`, the reciprocal focal distance on
a conic of eccentricity `e`. Charged leptons: `√m_k ∝ u` at three points `120°` apart, giving
`Q₃ = (1 + e²/2)/3`. Neutrinos with a massless lightest state: the two vertex values `e + 1` and
`e − 1`, giving `(m₃ + m₂)/(m₃ − m₂) = e` and `Q₂ = (1 + 1/e²)/2`. Koide's `2/3` and Alikhanov's
`3/4` are then the same condition `e² = 2` (Lean: `conic_ratio`, `alikhanov_conic`,
`alikhanov_ratio`, `koide_alikhanov_same`). Note that the quantity on the conic differs: `√m` for the charged
leptons, `m` itself (with `|u|` at the far vertex, where `u = 1 − e < 0`) for the neutrinos; the
common element is the eccentricity, not a common mass formula. We did not find this form in the
parts of the three papers that we read (the third in full, the first two in part); we have not
searched for it systematically. It explains nothing by itself. The phase `2/9` does
not enter the neutrino relation, and Brannen's own neutrino formula is disfavoured by the same
JUNO data at `3.2σ`.

## 6. Radiative stability of the phase

At one loop the pole–running relation depends on the mass only through `ln m` (Sumino,
arXiv:0812.2090, eq. (2)), so to first order `m → m^{1+κ}`. Numerically `dQ/dκ = +0.330` and
`dδ/dκ = −0.312`: the phase is as sensitive as `Q`. QED alone (`κ = 3α/2π`) gives `Q = 0.66781`,
`δ = 0.22114`. In Sumino's mechanism the family-gauge contribution cancels the logarithm at
`α = α_F/4`; then `κ = 0`, *all* mass ratios are preserved, and therefore `δ` is protected together
with `Q`. This is an immediate consequence of Sumino's formulas rather than a new result; we note
it because we did not find the second invariant mentioned explicitly
(Lean, bookkeeping identities only: `koide_scale_invariant`, `brannen_scale_invariant`,
`sumino_cancellation`).

## 7. A testable number

`m_e/m_μ` is known to `2·10⁻⁸`, so the two relations cannot both be exact: with `Q = 2/3` and
`δ = 2/9` imposed, the predicted `m_μ/m_e` exceeds the measured one by a relative
`9.83·10⁻⁶` (about `450σ`). Each single relation predicts `m_τ` from `m_e, m_μ`:
`1776.9690` MeV (`Q` exact) or `1776.9665` MeV (`δ` exact), indistinguishable in practice.
If instead both are exact for some corrected masses `m_k(1 + ε_k)`, the answer depends on how the
correction acts on the τ:

| assumption | `m_τ` (MeV) |
|---|---|
| `ε_τ = ε_e` | `1776.9850` |
| `ε_τ = ε_μ` | `1776.9675` |
| equal steps `e → μ → τ` | `1776.9500` |

Measured: `1776.93 ± 0.09` MeV. The values are `0.0175` MeV apart; separating
neighbours clearly needs a precision of about `0.005` MeV.

An observation, not a result: the required shift is `ε_μ − ε_e = −1.8223(41)·(α/π)²`. Of twenty
candidate forms fixed in advance, `−(1 + π²/12)(α/π)²` fits at `0.05σ` (and `−11/6` lies at `−2.7σ`); mass-dependent forms
fail. In a crude model (eight coefficients drawn uniformly from `[−2.1, −1.6]`) a fit this close
occurs by chance in about `1 %` of cases. We know no origin for
this coefficient (two-loop mass relations do contain `π²/12`, with other rational parts).

## 8. What is not claimed, and what is already known

* No mechanism for `Q = 2/3` or `δ = 2/9` is derived here. About ten simple single-process models
  were tried and failed; they are listed in `docs/KOIDE_BRIDGES.md`.
* The spin-½ / two-component construction of Koide's cone and the harmonic sum with unit
  normalisation are in arXiv:2605.10245 (Shulga), where the unit factor `λ_B = 1` is explicitly
  called a normalisation. Our "one radian" is the same open factor.
* Lepton mixing from a circulant charged-lepton matrix and the silver neutrino texture was
  studied by Strumia (arXiv:2610.10696), where with two free phases it is fitted; a catalogue of
  such textures is arXiv:2610.28143 (we read only its abstract). Our version without free phases
  (108 variants fixed in advance) gives no acceptable variant, which does not contradict Strumia. The eigenvectors of a circulant do not depend on its
  entries, so the phase `δ` cannot enter the mixing (Lean: `circulant_fourier_row₁`–`₃`).
* No second instance of the angle `2/9` was found (quarks, neutrinos).
* "Not found" in this note means not found in a limited search, not a claim of novelty.

## 9. Reproducibility

```
python3 scripts/koide_bridges.py     # the numbers of sections 2, 3, 5–8
python3 scripts/koide_chance.py      # section 4
lake build && bash scripts/check_forbidden.sh
```

Lean `v4.36.0` with Mathlib; thirty modules `FHQM/Koide*.lean`, each with a test file that restates
the theorems and checks that they depend only on `propext`, `Classical.choice`, `Quot.sound`. The
sources contain no `sorry`, no added axioms and no `native_decide`.

## References

* Y. Koide, Lett. Nuovo Cim. 34 (1982) 201; Phys. Lett. B 120 (1983) 161.
* C. Brannen, "The lepton masses" (2006, unpublished note).
* Y. Sumino, arXiv:0812.2090, arXiv:0812.2103.
* I. Alikhanov, arXiv:2601.18781, arXiv:2610.06738.
* A. Strumia, arXiv:2610.10696.
* "A Catalog of Lepton Mass Textures from Koide and Alikhanov Relations", arXiv:2610.28143.
* K. Shulga, arXiv:2605.10245.
* Running masses at `M_Z`: arXiv:2009.04851.
