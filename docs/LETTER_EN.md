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

* an exact `2/9` rad cannot arise when the square roots of the masses are roots of a polynomial
  with algebraic coefficients (given Lindemann–Weierstrass);
* an estimate, by a procedure fixed before the computation, of how often two coincidences of
  this precision occur by chance (about `3.5·10⁻⁶` for a fixed family of ten formulas, with the caveats spelled out);
* one geometric form covering Koide's relation and Alikhanov's neutrino relation;
* τ-mass values that would discriminate between ways of making both relations exact.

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
other directions (section 3 of the note): each gives the rational number `2/9` as a shape factor
and needs one product set to one. My question: do you see any principle that could fix `λ_B`, and
is the reading of the same number as a zero-point energy difference between a thrice-wound circle
and three single circles, `(1/3 − 3) ζ(−1) = 2/9`, known to you?

**For A. Strumia (arXiv:2610.10696).** I used your `Q_N = (N + 1)/(2N)` and the silver texture.
Section 5 of the note writes both relations as one condition `e² = 2` on a conic; section 8 notes
that without free phases the circulant-plus-silver mixing has no acceptable variant, consistent
with your fit. My question: is the chance estimate of section 4 a reasonable way to quantify the
look-elsewhere effect here, or is there a standard that you would use instead?

**For I. Alikhanov (arXiv:2601.18781, 2610.06738).** Section 5 of the note puts your relation and
Koide's into one statement: three points `120°` apart on a conic for the charged leptons, the two
vertices of the same conic for the neutrinos, both with `e² = 2`. My recomputation of your ratio
with the 207-day JUNO data, `1.4143 ± 0.0037`, agrees with the value in your arXiv:2610.06738. My question: is this common form already known, and do
you see a reason why the same eccentricity should appear in both sectors?
