# Notes on the Koide relation and the Brannen phase

*One line in the hyperbolic plane, a no-go statement, a chance estimate, and machine-checked identities*

Oleksandr Zhovnirovych — November 2026 — repository: <https://github.com/alexzhovnir/fhqm-lean>

## 1. Summary

The charged-lepton pole masses satisfy two simple relations at the level of `10⁻⁵`: Koide's ratio
`Q = 2/3` and Brannen's phase `δ = 2/9` rad. **We do not derive either number.** This note collects
what a search for a mechanism left behind that we believe survives criticism:

1. a single figure for both numbers: the three `√m_k` are the Lorentz products of the three
   vertices of an ideal triangle of the hyperbolic plane with one line; Koide's relation is the
   distance of the line from the centre, the phase is its direction, the electron mass is the
   small angle by which the line misses a vertex, and the silver neutrino texture (Alikhanov's
   relation with a massless lightest state) is, up to signs, the same line seen from boundary
   points aligned with it (sections 3, 6);
2. an exact `2/9` rad cannot come from any mechanism in which the square roots of the masses are
   roots of a polynomial with algebraic coefficients (conditional on Lindemann–Weierstrass);
3. an estimate of how often two such coincidences occur by chance for a fixed family of formulas;
4. radiative corrections: the phase is as protected as `Q`, and simple one-loop potentials along
   the flat direction do not predict `2/9` — at natural scales they drive the phase to an end of
   its interval;
5. the τ-mass values that would discriminate between ways of making both relations exact.

All exact statements are formalised in Lean 4 with Mathlib; all numbers are reproduced by two
scripts (section 10). Section 9 lists what is not claimed and what is already in the literature.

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

## 3. One line seen from three ideal points

![The lepton spectrum as one line of the hyperbolic plane](paper/fig_line_en.png)

Use the hyperboloid model, with the product `⟨u, w⟩ = −u₀w₀ + u₁w₁ + u₂w₂`. An ideal point in the
direction `a` is the null vector `v(a) = (1, cos a, sin a)`. A line at the distance `p` from the
centre, whose perpendicular from the centre points in the direction `φ`, has the unit space-like
normal `n = (sinh p, cosh p cos φ, cosh p sin φ)`. Then

`⟨v(a), n⟩ = −sinh p + cosh p cos(a − φ)`.

Take the three vertices of an ideal triangle, `a_k = 2πk/3`. With `sinh p = 1` (so `cosh p = √2`,
`p = ln(1 + √2)`) the three products are, up to an overall sign, Brannen's
`1 + √2 cos(δ + 2πk/3)`, with `φ = π − δ` when the τ vertex is at `0°`. Geometrically `|⟨v_k, n⟩|`
is the size `c` of the horocycle `{x : −⟨x, v_k⟩ = c}` at the vertex `k` that touches the line
(`c = 1` is the horocycle through the centre; `c` is proportional to the arc the horocycle cuts
between two fixed geodesics into the vertex, not to its Euclidean radius in a disc picture). Hence:

| lepton fact | in the figure |
|---|---|
| Koide's relation `Q = 2/3` | the line is at the distance `ln(1 + √2)` from the centre: its angle of parallelism is `45°` |
| the phase `δ` | the tilt of the perpendicular from the direction to the midpoint of a side |
| a massless electron (`δ = π/12`) | the line ends at a vertex |
| the actual electron | the line misses the vertex by `ε = π/12 − δ = 2.27°`, and `√m_e/a = sin ε + 1 − cos ε = ε + ε²/2 + …` (`0.04035`) |
| `N` generations with modulus `√(N−1)` | `tanh p = 1/√(N−1)`: the cosine of the angle between the diagonal and an edge of the `(N−1)`-cube |

The data reproduce the three sizes `0.04035`, `0.58021`, `2.37944` to `2·10⁻⁵`, which is the known
`10⁻⁵` discrepancy of section 8, not a new error. The line lies wholly outside the triangle,
beyond the side joining the electron's and the muon's vertices. So "why is the electron light"
and "why `2/9`" are one question: why does the line stop `2.27°` short of the vertex.

This is a reformulation, not a mechanism. The first row is Foot's observation (hep-ph/9402242)
that `(√m_e, √m_μ, √m_τ)` makes `45°` with `(1, 1, 1)`, moved to the hyperbolic plane; Foot's note
does not discuss the azimuth. The nearest prior form we know is Kocik's (arXiv:1201.2067), who
writes Koide's relation for circles as vectors of a Minkowski space; horocycles are such circles.
We did not find the hyperbolic-plane form, the reading of the phase as a direction, or the "gap"
form of the electron mass in the literature we searched (two targeted queries, not exhaustive;
one returned paper, hep-ph/0702288, we have not read).

An equivalent algebraic form: with `S` the `120°` turn about the cube diagonal and
`L = (i/√3)(S − S⁻¹)` (a spin-1 angular momentum along that axis), the root-mass matrix is
`1 + bS + b̄S⁻¹ = α + β(1 − L²) + γL`, `α = 1 − cos δ/√2`, `β = 3cos δ/√2`, `γ = √(3/2) sin δ`.
The τ is the `m = 0` state, the muon and the electron are `m = ±1`, and the electron is light
because `γ/α = 0.870` is close to `1` (Lean: `startet_level_axis`, `startet_level_plus`,
`startet_level_minus`, `startet_ellipse` in `FHQM/KoideStarTetrahedron.lean`). One search did not find
this form; a special case at the massless point is in our own earlier notes.

**The angle is a length.** The line is tangent to the circle of radius `C = ln(1 + √2)` about the
centre. A circle of radius `p` in the hyperbolic plane has circumference `2π sinh p`, and Koide's
relation is `sinh C = 1`: on this circle an arc has the same length, in the natural unit of the
plane, as its angle in radians. Brannen's phase is therefore the length `2/9` travelled by the
point of contact (Lean: `koide_circle_unit`, `koide_circle_arc` in `FHQM/KoideEdges.lean`). This
holds for three generations only (`sinh p = 1/√(N − 2)` in general). It does not explain the value,
but it removes the oddity of a rational number of radians: lengths and areas in this unit carry no
`π`. In the same ideal triangle with its inscribed circle the horocycle arcs between two sides are
`2, 1, 2/3, 2/9`; each equals the area of the cusp beyond it and hence, by Gauss–Bonnet, the
rotation of a vector carried around that cusp. We do not know why the third of them should be
selected (`scripts/koide_bridges.py`, sections AH, AI).

Two further exact restatements (section AJ of the script). (i) The loop "along the horocycle
between the two points of contact of the inscribed circle (its length is exactly `1`), straight
towards the vertex by the diameter `ln 3` of that circle, back along the horocycle, straight back"
encloses the area `1 − 1/3 = 2/3 = 3δ`; a vector carried around it turns by this amount. This
singles out a canonical region but holds for three vertices only. (ii) If the three roots are
taken as boundary points of a second hyperbolic plane, the order-three Möbius map permuting them
is a rotation about `z₀ = 1 − e^{−3iδ}/√2`; the centres of all Koide triples lie on the line with
ends `1 ± 1/√2`, at distance `C` from the line joining `0` and `∞`, the massless-electron triple
being the nearest point, and `3δ` is the angle of parallelism for the distance of `z₀` from the
top of that line. The lepton values of these lengths are not simple.

**A physical reading (section AK).** The hyperbolic plane is the velocity space of special
relativity; an ideal point is the direction of a light ray ("a star"), a horocycle about it is the
set of velocities at which that light has a fixed Doppler factor, and a line to it is flight
straight along the ray. The field of a light wave (crossed fields, `E = cB`) moves the velocity of
a charge along a horocycle, the arc being the transverse momentum in units of `mc`. The loop
above is then: a kick of unit arc, flight away from the star until its light is red-shifted three
times (`v = 4c/5`), the kick back, the flight back. A torque-free gyroscope carried around it turns
by exactly `2/3` (Thomas–Wigner rotation = enclosed area); the four Lorentz transformations
multiply to the identity, so a spin with `g = 2` does not turn, and for general `g` the turn is
`(1 − g/2)·2/3` (checked numerically with the BMT equation). In the same language the Koide circle
is the speed `c/√2`, i.e. `p = mc`, and the three `√m_k` are the longitudinal momenta, in the frame
of an observer flying at that speed, of the light of three equal stars `120°` apart; the electron
is light because its star is seen `3.14°` from abeam. This is a dictionary, not a derivation:
nothing we tried fixes the heading (radiation pressure of the three stars selects only the
symmetric headings `δ = 0` or `π/3`).

**The figure as one event (section AL).** The ideal triangle with its inscribed circle is the
kinematic diagram of a single known process: Compton scattering of a photon whose energy equals
the electron's rest energy (`ε = 1`), off an electron at rest. The recoil velocities lie on a
circle about the centre-of-mass velocity (`v = ε/(1 + ε) = 1/2`) through the rest point; this is
the inscribed circle (`tanh r = 1/2`). Its diameter `ln 3` is backscattering (the photon keeps
`1/3`, the electron gets `2/3`, `v = 4c/5`). The boost to the centre of mass turns the laboratory
angles `60°, 90°, 180°` into `90°, 120°, 180°`: the incoming ray and the two rays scattered through
a right angle are the vertices of the triangle, and the electron before and after is at the three
points of contact; the incoming ray, the two rays scattered through `60°` and the backscattered one
are the vertices of an ideal square about the same centre, whose inscribed circle is the Koide
circle. A step of `1/n` of a turn about the centre of mass is a right angle in the rest frame only
for `n = 3` (Lean: `right_angle_third_turn` in `FHQM/KoideCompton.lean`). The triangle and the
square of one event share the incoming ray, which gives `δ = π/12`, a massless electron; the
measured masses correspond to the side of the square turned by `2.27°`, and none of 22 natural
angles of the event (Klein–Nishina extrema and averages, recoil angles, Wigner rotations) fixes
that turn.

**Koide's number as a rotational average.** Take three unit vectors on a cone about an axis — one
vector turned by three angles — and the eigenvalues of their Gram matrix (their mean is `1`). The
Koide number of these eigenvalues, averaged over independent rotations, is
`(1 + 2c² + (1 − c)²)/3` with `c` the squared cosine of the cone angle; it equals `2/3` exactly for
`c = 0` (coplanar vectors, one zero eigenvalue) and `c = 2/3`, the angle between a three-fold axis
of a regular tetrahedron and an edge at that vertex (Lean: `cone_square_integral`,
`cone_average_iff`, `cone_koide_average_iff`). This is an average, not the relation itself, it is
special to three dimensions, and the identification of the eigenvalues with `√m` is an assumption;
the phase is not fixed by it (section AE).

Lean (`FHQM/KoideIdealTriangle.lean`; elementary identities with `sinh p = 1`, `cosh p = √2` written in):
`lepton_line`, `lepton_line_unit`, `ideal_point_null`, `lepton_line_massless`, `electron_gap`,
`cube_parallelism` (the last one only states `(1/√(N−1))² = 1/(N−1)`).

**The figure does not fix the direction.** We tested the natural positions of the line with
respect to the ideal triangle, its inscribed circle and the horocycles at its vertices (lists
fixed in advance, the pre-registration log, sections 15–16): tangency to the horocycle whose arc
inside the triangle is `2/3` gives `δ = 0.2201` (`−0.95 %`, hundreds of σ); the next nearest
position is `18 %` away. Extrema of symmetric functions of the masses along the Koide circle sit at the ends of the
interval `0 ≤ δ ≤ π/12`; the cross-ratios of the five boundary points are not simple fractions
(denominators up to 12).

**A process instead of a figure (sections AM–AW).** Take as the elementary act the scattering of a
photon of energy `mc²` (in the electron's rest frame of the moment) through a right angle. The
scattered photon then again has the energy `mc²` in the frame of the recoiled electron, so the act
reproduces its own conditions. If the next photon travels along the one just created, the centre of
mass is the same for every act, the electron's states lie on one recoil circle, and the path closes
after exactly three acts (the triangle of the points of contact; Lean: `creation_closes`); with
the opposite choice the path is a horocycle with unit arcs (`creation_horocycle`). Scattering
through `60°` closes after four acts on the same circle. Averaged over a closed round the electron
holds `1/3` of the photon's energy and the light `2/3`, for any number of acts.

*Mass as a product.* With `c = cos A`, `s = sin A`, `2(1 − c)(1 − s) = (1 − c − s)²`
(`left_right_product`): each `m_k` is the product of two shares, `m_k = 18 p^L_k p^R_k`,
`p^L_k = (1 − cos(a_k − ψ))/3`, `p^R_k = (1 − cos(a_k − ψ − π/2))/3`, the two rays of the lepton
line. The probability that the two distributions meet in one generation is `(1 + cos χ/2)/3` for
rays at the angle `χ`; Koide's relation (`χ = π/2`) says it equals `1/3`, i.e. "left" and "right"
are uncorrelated. The electron is light because it is almost absent from one of the two
(`p^L_e = 2.6·10⁻⁴`); in the ideal act that share is exactly zero.

*What can break the ideal.* Starting from the ideal triple `0 : (3−√3)/2 : (3+√3)/2` and fitting
one parameter to the electron's root, only a rigid turn of the pair of rays keeps Koide's number;
a turn of one ray, a common shift of the roots or of the masses, singling out one generation all
miss `2/3` by `1–3 %` (thousands of standard errors); corrections proportional to the mass or its
logarithm, and a second centre sharing the incoming ray, leave the electron massless.

*Controls and negatives.* None of this fixes the angle. A pool of 146 numbers of the process comes
as close to foreign angles as to the measured one (11 % of 5000 random angles do better). The
Klein–Nishina average of the turn per act, `⟨e^{iθ*}⟩`, has neither the modulus `1/√2` nor the
phase, at `ε = 1`, at any other photon energy, or for circularly polarised light on a polarised
electron (formula checked from Dirac matrices, `scripts/compton_polarized_check.py`). The golden
ratio is no better a rival than chance. Seen from the electron's own state the line is turned by
`2/9` rad, seen from the incoming ray by `2.27°`; the plain number belongs to the first view only.
The exact decodings above hold for any value of the angle: they account for Koide's relation and
for "three", not for `2/9`.

## 4. Why an exact 2/9 rad is hard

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

A second, unconditional restriction concerns Koide's relation alone. For the roots it reads
`x² + y² + z² = 4(xy + yz + zx)`, and this form has no integer solution except zero (from it,
`(z − 2(x + y))² = 3(x² + 4xy + y²)`, then descent modulo 3). Hence the three `√m_k` are never in
rational ratios, and no spectrum given by integer quantum numbers satisfies Koide's relation
(Lean: `koide_no_integer_solution` in `FHQM/KoideRational.lean`). The statement is elementary; one
search did not find it in the literature.

A corollary for the figure of section 3. A line preserved by a composition of reflections in the
sides of the ideal triangle and of its symmetries (an element of `PGL(2, ℤ)`) has its ends at the
roots of an integer form `[A, B, C]`, and its three products with the vertices are proportional to
`A`, `C`, `A + B + C` (checked numerically). Koide's relation for this triple is
`3(B² − 4AC) = (2A + B + 2C)²`, which has only the zero solution, so no such line is a Koide line
(Lean: `modular_axis_not_koide` in `FHQM/KoideRule.lean`). The same holds for every line with
rational ends in the frame where the vertices are `0`, `1`, `∞` (`rational_line_not_koide`).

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

One of these shape factors holds as a law in the number of generations. A circle of radius `x`
rolling inside the unit circle traces arcs of length `8x(1 − x)`; for `N` cusps (`x = 1/N`) one
arc is `(N − 1)/N²` of `8`, the arch of the cycloid generated by the fixed unit circle, i.e. `2/9`
for the deltoid (Lean: `hypocycloid_arc`,
`hypocycloid_generations`). It is the same `x(1 − x)` as the deflection of a string pressed at the
point `x`, and it leaves the unit of length open in the same way.

## 5. How likely are two such coincidences by chance?

The procedure was written down and committed before the computation (the pre-registration log,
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

## 6. Neutrinos on the same line: the Koide and Alikhanov relations

Alikhanov (arXiv:2601.18781, 2610.06738) proposed
`(√Δm²₃₁ + √Δm²₂₁)/(√Δm²₃₁ − √Δm²₂₁) = √2`; with the 207-day JUNO data we recompute the left-hand
side as `1.4143 ± 0.0037`. Strumia (arXiv:2610.10696) writes both relations as
`Q_N = (N + 1)/(2N)` and gives textures. Those results are theirs.

What we add is the figure of section 3. The same line (`sinh p = 1`), seen from the ideal points
at `0°`, `45°` and `180°` from its perpendicular, gives `√2 − 1`, `0`, `−(√2 + 1)`: the silver
texture, i.e. Alikhanov's relation with a massless lightest state (Lean: `neutrino_square_side`).
The two ends of the line are `90°` apart, so it is a side of the ideal square; the neutrino
observers are the boundary point above the middle of that side (`√2 − 1`), one of its own ends
(`0`) and the boundary point opposite to its middle (`√2 + 1`).
In this picture the two sectors use one line and differ in where the observers stand: aligned
with the line for the neutrinos, turned by `δ` (as a triangle against a square) for the charged
leptons. Three differences must be kept in view: the products are `√m` for the charged leptons
and `m` itself for the neutrinos; the three neutrino products have signs `+, 0, −` (the observers
are on both sides of the line) and the masses are their absolute values, while the three
charged-lepton products have one sign; and the regular position of triangle against square
(`δ = π/12`, the twelve-fold star) is the massless electron, not the observed one.

Equivalently (our earlier form): with `u(ν) = 1 + e cos ν` on a conic of eccentricity `e`, Koide's
`2/3` and Alikhanov's `3/4` are the same condition `e² = 2` (Lean: `koide_alikhanov_same`).
We did not find either form in the parts of the three papers that we read (the third in full, the
first two in part). It explains nothing by itself. Brannen's own neutrino formula is disfavoured
by the same JUNO data at `3.2σ`.

## 7. Radiative corrections: stability, and no selection of the phase

At one loop the pole–running relation depends on the mass only through `ln m` (Sumino,
arXiv:0812.2090, eq. (2)), so to first order `m → m^{1+κ}`. Numerically `dQ/dκ = +0.330` and
`dδ/dκ = −0.312`: the phase is as sensitive as `Q`. QED alone (`κ = 3α/2π`) gives `Q = 0.66781`,
`δ = 0.22114`. In Sumino's mechanism the family-gauge contribution cancels the logarithm at
`α = α_F/4`; then `κ = 0`, *all* mass ratios are preserved, and therefore `δ` is protected together
with `Q`. This is an immediate consequence of Sumino's formulas rather than a new result; we note
it because we did not find the second invariant mentioned explicitly
(Lean, bookkeeping identities only: `koide_scale_invariant`, `brannen_scale_invariant`,
`sumino_cancellation`).

**Do loops select the phase?** In models of the Koide–Sumino type the potential fixes `Q` and
leaves `δ` as a flat direction, which loop corrections should lift. We computed the one-loop
potential as a function of `δ` on `0 < δ < π/12` for four contents (charged leptons; nine family
gauge bosons with `M_ij² = m_i + m_j`; scalars with masses `∝ √m_k`; leptons plus bosons), with
unit coefficients and an arbitrary relative weight, each at three renormalisation scales chosen
in advance as natural (the pre-registration log, section 18). In all twelve cases the potential is
monotonic: it drives `δ` to `0` (two equal masses) or to `π/12` (a massless electron). A
stationary point can be placed at `2/9` by tuning the scale (to `0.61`, `1.39`, `1.12`, `0.65` of
the nearest natural one). For these four contents and signs it is then a maximum; with the
opposite statistics on the same spectrum it is a minimum. Either way one tuned quantity fixes
one number, so nothing is predicted — and since the coefficient of `ln μ²` itself depends on
`δ`, "tuning the scale" is equivalent to a free `δ`-dependent tree-level coupling, and the
"natural" scales are a heuristic. Caveats: the boson mass formula is the standard estimate and
was not checked against Sumino's text; only these four potentials were tried; a search found no
paper that fixes Brannen's phase by a loop potential.

## 8. A testable number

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

*What this means for the question itself.* If Koide's relation is exact, the angle follows from
`m_μ/m_e` alone: `δ = 0.222222047 ± 4·10⁻¹⁰`, which differs from `2/9` by `1.75·10⁻⁷`. So "why is
the angle exactly `2/9`" may be the wrong question: at most one of the two fractions is exact, and
the other holds to about one part in a million. That is the pattern of a simple leading value with
a small correction, or of an accident; the mass data cannot tell these apart, and neither can any
of the constructions in this note. Only a better `m_τ` can say which fraction survives.

An observation, not a result: the required shift is `ε_μ − ε_e = −1.8223(41)·(α/π)²`. Of twenty
candidate forms fixed in advance, `−(1 + π²/12)(α/π)²` fits at `0.05σ` (and `−11/6` lies at `−2.7σ`); mass-dependent forms
fail. In a crude model (eight coefficients drawn uniformly from `[−2.1, −1.6]`) a fit this close
occurs by chance in about `1 %` of cases. We know no origin for
this coefficient (two-loop mass relations do contain `π²/12`, with other rational parts).

*Later checks.*

* If the two rays turn at rates `a : b`, the angle is `δ = 45°·(a − b)/(a + b)`. The ratio `2 : 1`
  gives exactly `15° = π/12`, the ideal configuration with a massless electron; the leptons need
  `1.78919 : 1`. In the family of growth rules `a_{n+1} = a_n + k·a_{n−1}` the value `k = 2` gives
  the ideal, `k = 1` (Fibonacci) gives `10.62°`, the leptons need `k = 1.412005`, and `k = √2`
  gives `12.7424°`, twenty-seven errors away.
* "A simple value times `(1 ± x)`" with `x` from a list of twelve radiative-size corrections gives
  four hits against the three-mass angle, but so do `41 %` of random values; against the angle
  with Koide's relation exact there is none.
* Among the quantities each construction needs, only `δ = 2/9` and `3δ = 2/3` are simple: read as
  an action, the angle is `2/3 ħ` per triple of generations. This restates the number; it does not
  derive it.
* Taking `δ = 2/9` as a given constant together with an exact Koide relation fixes the ratios:
  `m_μ/m_e = 206.7703160` against the measured `206.7682830 ± 0.0000045` (`+9.8·10⁻⁶`, 452
  errors), `m_τ/m_e = 3477.473` (`0.6` errors), `m_τ/m_μ = 16.81805` (`0.4` errors). Both fractions
  would be exact if the electron were `5.0` eV lighter or the muon `1.04` keV heavier — the shift
  quoted above. With `δ = 2/9` exact and Koide's number free, `Q − 2/3 = −1.4·10⁻⁷`.

So three readings remain: Koide's relation is exact and the angle is only near `2/9`; the angle is
exact and Koide's number is only near `2/3`; or both are exact and a correction of relative size
`10⁻⁵` acts on the masses. They predict `m_τ = 1776.9690`, `1776.9665` and, for the
self-consistent condition `3δ = Q`, `1776.9670` MeV. The outer two differ by `2.5` keV; the
present error is `90` keV, so about a hundredfold improvement is needed.

## 9. What is not claimed, and what is already known

* No mechanism for `Q = 2/3` or `δ = 2/9` is derived here. About a hundred geometric and physical
  candidates for the phase were tested against lists fixed in advance and failed; they are in
  the working log and the pre-registration log.
* The `45°` form of Koide's relation is Foot's (hep-ph/9402242).
* `M_W/M_Z` equals `ln(1 + √2)`, the distance of the lepton line, within the direct measurements
  (`0.881357 ± 0.000147` against `0.881374`, PDG 2024 without CDF; `M_W = 80.3707` GeV would be
  exact). This coincidence is H. de Vries's, quoted by Rivero (hep-ph/0606171) as
  `cos θ_W = arcsinh 1`. The Standard Model fit gives `cos θ_W = 0.881204 ± 0.000057`, `3σ` lower,
  and in our count a match of this kind arises by chance in about `1 %` of trials (more if the
  hundreds of comparisons made in this project are counted). We attach no meaning to it.
* The quark triples `(c, b, t)` (Rodejohann and Zhang, arXiv:1101.5525) and `(−√s, √c, √b)`
  (Rivero, arXiv:1111.7232) — both known to us from the abstracts only — have, with PDG 2024
  masses as tabulated (different scales), `Q = 0.6692 ± 0.0003` (or `0.6626 ± 0.0012` with the
  MS-bar top mass) and `0.6748 ± 0.0008`: not `2/3` within errors.
* The spin-½ / two-component construction of Koide's cone and the harmonic sum with unit
  normalisation are in arXiv:2605.10245 (Shulga), where the unit factor `λ_B = 1` is explicitly
  called a normalisation. Our "one radian" is the same open factor.
* Lepton mixing from a circulant charged-lepton matrix and the silver neutrino texture was
  studied by Strumia (arXiv:2610.10696), where with two free phases it is fitted; a catalogue of
  such textures is arXiv:2610.28143 (we read only its abstract). Our version without free phases
  (108 variants fixed in advance) gives no acceptable variant, which does not contradict Strumia. The eigenvectors of a circulant do not depend on its
  entries, so the phase `δ` cannot enter the mixing (Lean: `circulant_fourier_row₁`–`₃`).
* Found in a literature review after this note was written (December 2026): the angle
  `π/12 − δ = 2.27°` by which the lepton line misses the vertex is Koide's `ε = 2.2676°`
  (arXiv:0706.2534, eq. 3.6), who also says of the phase `π/6 + 2/9` that "at present, there is
  no reason" for it; the circulant with the phase `π/12` and eigenvalues `1 : (2 − √3) : 0` — the
  ideal configuration with a massless electron — is Brannen's (arXiv:1006.3114, eqs. 29, 47); and
  the statement that the τ-mass predictions of exact `Q = 2/3` (`1776.9689` MeV) and of exact
  `δ = 2/9` (`1776.9664` MeV) are mutually incompatible is Żenczykowski's (arXiv:1210.4125).
  Section 8 of this note gives the same two numbers without that reference.
* No second instance of the angle `2/9` was found (quarks, neutrinos).
* "Not found" in this note means not found in a limited search, not a claim of novelty.

## 10. Reproducibility

```
python3 scripts/koide_bridges.py     # the numbers of sections 2–4, 6–9
python3 scripts/koide_chance.py      # section 5
lake build && bash scripts/check_forbidden.sh
```

Lean `v4.36.0` with Mathlib; thirty-six modules `FHQM/Koide*.lean`, each with a test file that restates
theorems and checks that they depend only on `propext`, `Classical.choice`, `Quot.sound`. The
sources contain no `sorry`, no added axioms and no `native_decide`.

## References

* Y. Koide, Lett. Nuovo Cim. 34 (1982) 201; Phys. Lett. B 120 (1983) 161.
* C. Brannen, "The lepton masses" (2006, unpublished note).
* R. Foot, arXiv:hep-ph/9402242.
* Y. Sumino, arXiv:0812.2090, arXiv:0812.2103.
* A. Rivero, arXiv:hep-ph/0606171; arXiv:1111.7232.
* W. Rodejohann, H. Zhang, arXiv:1101.5525.
* J. Kocik, arXiv:1201.2067.
* I. Alikhanov, arXiv:2601.18781, arXiv:2610.06738.
* A. Strumia, arXiv:2610.10696.
* "A Catalog of Lepton Mass Textures from Koide and Alikhanov Relations", arXiv:2610.28143.
* K. Shulga, arXiv:2605.10245.
* C. Brannen, arXiv:1006.3114 (Found. Phys. 40 (2010) 1681).
* Y. Koide, arXiv:0706.2534.
* P. Żenczykowski, arXiv:1210.4125.
* Running masses at `M_Z`: arXiv:2009.04851.
* Particle Data Group, Review of Particle Physics 2024 (electroweak review, summary tables).
