# Cover letter (draft)

To be sent by the author. Fill in the bracketed places; attach or link `docs/NOTE_EN.md`.
Use the common text plus the one paragraph written for the addressee.

---

**Subject:** A short note on the Koide relation and the Brannen phase — a question on your paper [arXiv number]

Dear Dr. [surname],

I am an independent researcher, not a professional physicist. Over the last months I have tried,
with the help of an AI assistant and the Lean proof checker, to find a mechanism behind the
Koide relation and Brannen's phase `2/9`. I did not find one. What remains is a short note
with the parts I believe are correct and checkable:

* one figure for both numbers: the three `√m` are the Lorentz products of the three vertices of an
  ideal triangle of the hyperbolic plane with a single line; Koide's relation is the distance of
  the line (angle of parallelism `45°`), the phase is its direction, and the electron mass is the
  `2.27°` by which the line misses a vertex;
* an exact `2/9` rad cannot arise when the square roots of the masses are roots of a polynomial
  with algebraic coefficients (given Lindemann–Weierstrass);
* an estimate, by a procedure fixed before the computation, of how often two coincidences of
  this precision occur by chance (about `3.5·10⁻⁶` for a fixed family of ten formulas, with the caveats spelled out);
* the same line, seen from boundary points aligned with it, gives the silver neutrino texture
  (Alikhanov's relation with a massless lightest state), up to signs;
* simple one-loop potentials along the flat direction do not predict `2/9` (at natural scales
  they drive the phase to an end of its interval);
* a physical reading of the figure: it is the kinematic diagram of Compton scattering of a photon
  with the electron's rest energy (recoil circle = inscribed circle; a right angle in the rest
  frame is `120°` about the centre of mass, and this happens only for three); each mass is a
  product of two shares, and Koide's relation says the two are uncorrelated; the ideal case has a
  massless electron, and only a rigid turn can break it without spoiling Koide's relation;
* τ-mass values that would discriminate between ways of making both relations exact: with the
  electron and muon masses fixed, `1776.9690` MeV if Koide's relation is exact, `1776.9665` MeV if
  the angle is exactly `2/9`, `1776.9670` MeV if `3δ = Q` (both fractions exact at once would put
  `m_μ/m_e` 452 errors from its measured value).

All exact statements are formalised in Lean 4; all numbers are reproduced by two short scripts.
The note says explicitly what is not claimed and what is already in your and others' papers.

[paragraph for the addressee — see below]

I would be grateful for any comment, including "this is known" or "this is wrong".

Note: [link to `docs/NOTE_EN.md`]
Repository: https://github.com/alexzhovnir/fhqm-lean

With best regards,
[name]
[e-mail]

---

## Paragraphs for the addressee

**For K. Shulga (arXiv:2605.10245).** Your paper derives `γ = 2λ_B/9` from the harmonic
sum and states that `λ_B = 1` is a normalisation. I arrived at the same open factor from several
other directions (section 4 of the note): each gives the rational number `2/9` as a shape factor
and needs one product set to one. My question: do you see any principle that could fix `λ_B`, and
is the reading of the same number as a zero-point energy difference between a thrice-wound circle
and three single circles, `(1/3 − 3) ζ(−1) = 2/9`, known to you?

**For A. Strumia (arXiv:2610.10696).** I used your `Q_N = (N + 1)/(2N)` and the silver texture.
Section 6 of the note puts both relations on one line of the hyperbolic plane; section 9 notes
that without free phases the circulant-plus-silver mixing has no acceptable variant, consistent
with your fit. Section 7 reports that simple one-loop potentials along the flat direction `δ` are
monotonic at natural scales and reach `2/9` only with a tuned scale. My questions: is this
negative result known, and is the chance estimate of section 5 a reasonable way to quantify the
look-elsewhere effect here?

**For I. Alikhanov (arXiv:2601.18781, 2610.06738).** Section 6 of the note puts your relation and
Koide's into one figure: a single line of the hyperbolic plane at the distance `ln(1 + √2)` from the
centre. Seen from the three vertices of an ideal triangle it gives the charged leptons; seen from
boundary points aligned with it, it gives `√2 − 1`, `0`, `√2 + 1` up to signs. My recomputation of your ratio
with the 207-day JUNO data, `1.4143 ± 0.0037`, agrees with the value in your arXiv:2610.06738. My question: is this common form already known, and do
you see a reason why the same line should serve both sectors?
