# The ideal Koide configuration and the tree-level Compton amplitude

*An addendum to the paper, written after it was circulated (December 2026) and revised after an
independent audit in two rounds (reviewers, then sceptics set against the reviewers). No mechanism
for the measured phase is derived.*

## 0. What is claimed, and with what status

**Bottom line (added after a review "as a scattering specialist would read it").** The computations
below are correct; the bridge from them to lepton masses is not built. Three links are unproven:
the three photon directions are identified with three generations; numbers of the restricted
amplitude are read as `√m`, whereas masses in scattering theory are poles (and `γe → γe` has no
pole but the electron itself); the forward amplitude enters with weight one, and with any other
weight the result disappears. In the physically meaningful object — the amplitude on all
directions, whose spectrum gives the partial-wave eigenphases — there is no Koide triple
(`scripts/koide_bridges.py`, section CG). What is a rigorous statement about scattering: along
`ε·tan(θ/2) = 1` (photon energy `ε` in units of `m`, rest-frame angle `θ`), in particular at
`ε = 1` and a right angle, the spin–polarisation transfer operator between two directions is
defective — it has a single eigenstate (item 9 of section 2). The ideal triple of section 2 is
the elementary identity `2² = 2·2`: the Thomson forward amplitude `2` and `|t|² = 1 + ε = 2` at a
right angle.

The tree-level amplitude of Compton scattering, restricted to three photon directions at the
energy `s = 3m²`, reproduces the *ideal* Koide configuration: three numbers `0`, `3 − √3`,
`3 + √3` with Koide's number `2/3` and Brannen's phase `π/12`. It does not give the lepton
masses: the measured phase is `0.2222`, not `π/12 = 0.2618`.

How much is this? **One real condition, met at an energy fixed beforehand, plus discrete
choices.** The energy `s = 3m²` is fixed by the kinematics of the paper (three directions, each
act a right angle in the electron's rest frame). At a right angle the relevant quantity has the
phase `45°` at any energy (section 2, item 3), so the vanishing of one mean and Koide's `2/3`
are the *same* condition, `|t(120°)| = t(0)/√2`, and it holds there. In closed form (item 6 of
section 2) the three centres at any energy are `[9(s + m²)/(2(s + 3m²))](1 ± m/√s)` and
`−3(s − 3m²)/(s + 3m²)`: the single coincidence is that the third vanishes at the energy at which
Koide's number of the other two, `(1 + m²/s)/2`, is `2/3`. In one gauge this reads as "the triple
is the spectrum of the electron-pole diagram" (item 1 of section 2).

The reading assumptions, each of which loses the conjunction "one vanishing centre and `2/3`" if
made differently (computed): three coplanar directions; the mean over a symmetry type rather than
the levels themselves (the upper and the lower branches of the levels give `0.448` and, by
moduli, `0.548`); the forward amplitude as the on-site term with weight one (a weight `λ` gives
`(1 + 1/λ²)/3`); the means read as `√m` rather than `m` (`0.5505`). Parts of the result survive
some of these changes — for instance the vanishing centre exists in every odd ring. The symmetry
types themselves are not a choice: they are the irreducible types of the full symmetry group of
the three directions (section 1); only if the reflection in the plane is ignored do they merge
into `3, 0, 3` (Koide's number `1/2`).

Status labels used below:

* **[derived]** — an exact identity checked by computer algebra: `scripts/compton_ring_symbolic.py`
  (sympy, 85 checks with negative controls) for the planar ring, and
  `scripts/compton_groups_exact.py` (its own exact arithmetic and its own implementation of the
  matrix, 117 checks) for the symmetry types, the triangle and the tetrahedron. Two further
  independent derivations made in the audit agreed and are not in the repository. Not a
  derivation by hand;
* **[numerical]** — verified in double precision at the stated points (and, by independent
  reviewers, at thousands of random points and with 50-digit arithmetic);
* **[fitted]** — a closed form guessed from numbers and then verified numerically; not derived;
* **[by hand]** — a short derivation is given;
* **[assumed]** — a choice of the construction.

**What Lean certifies.** The Lean statements listed in section 8 are algebraic identities that
follow *once the closed forms are granted*. The Dirac algebra and the amplitudes are not
formalised in Lean; no statement below is "proved in Lean" in the sense of the physics.

## 1. Setting

Take tree-level Compton scattering `γ e → γ e` in the centre-of-mass frame. Units: `m = 1`; the
amplitude is `M = −e² T`. For a set of `N` photon directions consider the states "photon along
one of the directions, electron opposite", with two electron spin states and two linear
polarisations: `4N` states. The **restricted matrix** `H` is the matrix of `T` between these
states, including the forward amplitude on the diagonal blocks. It is Hermitian and does not
depend on the polarisation frames or on the spin axis **[numerical]**. That this finite matrix,
with the forward amplitude entering with weight one, is the object to look at is **[assumed]**.

For coplanar directions the reflection in the plane splits the internal states into two mirror
blocks ("spin up, normal polarisation" + "spin down, in-plane polarisation", and its mirror
image), and the turn by `2π/n` about the normal splits each block by an angular momentum about
the normal. We call the resulting sectors *symmetry types*. For three directions each type
contains two levels of `H`; the quantity used throughout is the **mean of `H` over a symmetry
type** (a sector trace), called a *centre*. That masses are to be read from the centres, and as
`√m`, is **[assumed]**.

The same three centres are obtained without choosing a mirror block **[derived]**: the full
symmetry group of the three directions (the third-turn about the normal, the reflection in the
plane, the half-turns about in-plane axes) has 24 elements on these states, all commuting with
`H` (the double group of `D₃h`); the twelve states split into three irreducible types of
dimension two, each occurring twice, and the means of `H` over the three types are the centres.
A half-turn maps the type `J` of one block to the type `−J` of the other. The means do not depend
on the choice of polarisation frames or of the spin axis.

Equivalently, let `u` be the scattering angle in the centre-of-mass frame, `θ` the angle in the
rest frame of the initial electron, `tan(θ/2) = tan(u/2)/√s`, `ε = (s − 1)/2` the photon energy
in that frame and `w = ω/ω′ = 1 + ε(1 − cos θ)`. Define the states at the direction `u` by
turning the states at the direction `0` about the normal (a turn by `2π` changes the sign of a
one-electron state). The amplitude between two directions then depends only on their difference;
call it the link operator `A(u)` (`2 × 2` for one block) and `t(u; s) = ½ Tr A(u)` the *symbol*.
The centres of a ring of `n` equally spaced directions with links between all pairs are

```
E_k = Σ_d t(2πd/n; s) · e^{−i d φ_k},        φ_k = (2k + 1)π/n,   d = 0, …, n − 1,
```

with the forward amplitude `t(0; s) = 2` as the term `d = 0`. For three directions

```
E_{π/3} = 2 + Re t + √3 Im t,      E_π = 2 − 2 Re t,      E_{5π/3} = 2 + Re t − √3 Im t,      t = t(120°; s).
```

## 2. The planar ring

1. **The triple is the spectrum of the direct diagram** **[numerical]**. In the gauge used here
   (transverse polarisations in the centre-of-mass frame; the split into two diagrams is gauge
   dependent, their sum is not) the direct (`s`-channel) diagram alone, restricted to any `N`
   directions whose unit vectors add up to zero, has the levels

   ```
   0  (4N − 4 times),      N(1 − m/√s),      N(1 + m/√s)   (twice each)
   ```

   at every energy (checked for the triangle, the square and the tetrahedron). Their Koide number
   is `(1 + m²/s)/2`: it equals `2/3` exactly at `s = 3m²`, whatever `N`. The zero is a selection
   rule: one virtual electron at rest cannot carry the angular momentum `3/2`. In terms of the
   symbol, `t_s = cos(u/2) + i sin(u/2)/√s` (a single harmonic of the in-plane angle at every
   energy), `Re t_u = 2 cos(u/2)(s − 1 + cos u)/((s + 1) + (s − 1) cos u)`, and each diagram
   gives half of the forward amplitude.

   For three directions the centres of the full matrix are `3 + √3, 0, 3 − √3` at `s = 3`, twice
   the centres of the direct diagram: in this gauge, at `s = 3m²` the crossed diagram contributes
   the same sector traces as the direct one (`2.366, 0, 0.634` each; at `s = 2` they are
   `2.561, 0, 0.439` and `2.049, 0.600, 0.351`), and `t_s = t_u = (1 + i)/2`. **This reading is
   gauge dependent**: after a shift of the in-plane polarisation vectors by `0.3·k/|k|` the sum
   is unchanged, but the direct diagram alone has the non-zero levels `2.546` and `5.074`
   (Koide's number `0.555`). What survives in every gauge tried is that the direct diagram has
   rank at most four and never reaches the type `3/2`; the gauge-invariant statement about the centres
   is item 6.
2. **Closed form of the symbol** **[derived]**.

   ```
   t(u; s) = { cos(u/2)·[(3s − 1) + (s + 1) cos u] + i·2(s + 1)·sin³(u/2)/√s } / [(s + 1) + (s − 1) cos u]
           = √w·e^{iθ/2} + (cos θ/√w)·e^{−iθ/2}.
   ```

   It satisfies `t(−u) = t(u)*` and `t(0; s) = 2` (the forward amplitude is `2·𝟙` at every
   energy). In the Thomson limit `s → 1` it is `2(cos³(u/2) + i sin³(u/2))`.
3. **A right angle in the rest frame** **[derived]**. There the term with `cos θ` drops out and
   `t = √(1 + ε)·e^{iπ/4}` at any energy: the phase is half the right angle because the spin is
   `1/2`; a spinless charged particle gives a real link. Three directions (`u = 120°`) are right
   angles only for `ε = 1` (`s = 3`), and then `|t| = √2`.
4. **`Re t = 2 cos(u/2)` only at `s = 3`** **[derived]**:
   `Re t − 2 cos(u/2) = cos(u/2)(1 − cos u)(s − 3)/((s + 1) + (s − 1) cos u)`. This is the same
   algebraic fact as the vanishing centre, not independent support, and it is a property of this
   particular trace (equal weights of both polarisations). In general **[by hand from item 2 and
   the elements of `A`; numerical check]** the Hermitian part of the link operator is

   ```
   (A + A†)/2 = 2 cos(u/2)·𝟙 + cos(u/2)(1 − cos u)·K(s)/((s + 1) + (s − 1) cos u),
   K(s) = [[s − 1, −i(s − 1)], [i(s − 1), s − 5]],
   ```

   with `K` independent of the angle and indefinite for every `s > 1` (determinant `−4(s − 1)`).
   "The real part is `2 cos(u/2)` at all angles" is therefore one linear condition,
   `Tr(ρK) = 0`, on the polarisation state `ρ`, and *some* state satisfies it at every energy:
   the normal polarisation alone at `s = 1`, the in-plane one at `s = 5`, equal weights at
   `s = 3`. At `s = 3` the link operator itself is not a single harmonic; only its trace is. For
   one state of total helicity `1/2` the amplitude is
   `2 cos(u/2)·((2s − 1) + cos u)/((s + 1) + (s − 1) cos u)` (modulus; numerical), which is
   `2 cos(u/2)` exactly at `s = 2` — there a genuine partial wave of angular momentum `1/2`. The
   harmonic of the trace at `s = 3` is not a partial wave.
5. **The centres of three directions** **[derived]**. At `s = 3`, `t(120°) = 1 + i` and

   ```
   E_k = 2·(1 + √2·cos(π/12 + 2πk/3)) = 3 + √3,  0,  3 − √3 .
   ```

   Read as `√m_k` they have Koide's number `2/3` and Brannen's phase `π/12`. **The zero is the
   mean of two levels, `+√2` and `−√2`; it is not an eigenvalue.** The twelve levels of the
   matrix are `3 + √3 ± √2`, `±√2`, `3 − √3 ± √2`, each twice; the smallest in modulus is `0.146`.
   A true zero level of the triangle exists only at `s = 4.5386` (numerical; `√s` is the real
   root of `x³ − x² − x − 3`), not at `s = 3`. With a vanishing centre Koide's relation by itself
   gives the phase `π/12`.

   The triple does appear as true levels in a smaller matrix **[numerical]**: keep one internal
   state per direction, the equal-weight superposition of "spin up, normal" and "spin down,
   in-plane" (an entangled spin–polarisation state). The `3 × 3` matrix then has the on-site term
   `2` and the link `1 + i`, and its levels are `0, 3 − √3, 3 + √3`. This is the centre rewritten
   as an expectation value — up to the factor `2` and a choice of phases, Brannen's circulant
   (section 6) — and its
   zero-level state is not an eigenstate of the full matrix (residual `√2`). Another one-state
   ring, spin along the normal with a circularly polarised photon, has the levels
   `0, 3 − √3/2, 3 + √3/2`: a zero, but Koide's number `13/24`.
6. **Only at `s = 3` on the closed ring of three, for `s > 1`** **[derived]**. For `u = 120°`,
   `Re t = (5s − 3)/(2(s + 3))`, `Im t = 3√3 (s + 1)/(2√s (s + 3))`; the vanishing centre needs
   `Re t = 1`, Koide's relation needs `|t|² = 2`, i.e. `(s − 3)(17s² − 9) = 0`. Hence at any
   energy the centres are

   ```
   E± = [9(s + 1)/(2(s + 3))]·(1 ± 1/√s),        E₀ = −3(s − 3)/(s + 3) :
   ```

   the two non-zero centres are always in the ratio `(√s + m)/(√s − m)`, and they are the two
   branches `±√s` of one function (the matrix at `−√s` is the matrix at `√s` conjugated by
   `Σ_a σ·n_a`, which exchanges the two types). Away from `s = 3`
   the angle `2/9` is reached (numerically) at `s = 1.2501` and `s = 2.7758`, with Koide's
   numbers `0.610` and `0.654`.
7. **Koide's relation as a balance** **[by hand]**. For any ring of three with on-site term `t₀`
   and link symbol `t`, the three centres have the sum `3t₀` and the sum of squares
   `3t₀² + 6|t|²`, so Koide's number is `(1 + 2|t|²/t₀²)/3`. It equals `2/3` exactly when
   `t₀² = 2|t|²`: "staying" and "hopping to the two neighbours" weigh the same.
8. **Odd rings** **[by hand, given item 4]**. At `s = 3` the centre at the Bloch phase `π` of a
   ring of `n = 2m + 1` directions with links between all pairs is
   `2 + 4 Σ_{d=1}^{m} (−1)^d cos(πd/n) = 2 Σ_{d=−m}^{m} e^{iπd(n+1)/n} = 0` (a finite geometric
   sum); numerically checked for `n ≤ 9`. Again a centre, not a level (in the audit the smallest
   levels were found to be `±0.643` for `n = 5` and `±0.241` for `n = 7`). With links between neighbours only (a different
   ring) the square also has a vanishing centre; with all pairs it has not.
9. **The inscribed circle and a double eigenvalue** **[derived]**. `|A₁₂| = |A₂₁| = √w − 1/√w`,
   `A₁₂ A₂₁ = ((w − 1)²/w)·e^{−iθ}`, `(Tr A)² − 4 det A = (4/w)·((w − 1)² − sin²θ)·e^{−iθ}`. For
   `0 < θ < π` the link operator has a double eigenvalue exactly where `w − 1 = sin θ`, i.e.
   `ε·tan(θ/2) = 1` — the condition that the recoil circle is inscribed in the ideal polygon. At
   the special point `A = (1 + i)/2 · [[3, −1], [1, 1]]`, a Jordan block with the eigenvalue
   `1 + i`.
10. **The phase as an area** **[numerical]**. In the fixed basis the phase of the element "spin
    up, normal → spin up, normal" is minus half the area of the triangle (rest frame,
    centre-of-mass frame, scattered photon) in velocity space, whose angles are `θ`, `π − u`,
    `0`. At the special point the area is `π/6`, one of the six pieces into which the medians cut
    the ideal triangle.

## 3. The regular ideal tetrahedron

1. **A right angle for every regular simplex** **[by hand]**. Take `N` equal light-like vectors
   pointing to the vertices of a regular simplex, the photon being one of them and the electron
   the sum of the other `N − 1`. Then `s = N/(N − 2)`, the centre-of-mass angle has
   `cos = −1/(N − 1)`, and the angle in the rest frame is a right angle for every `N`, with
   `ε = 1/(N − 2)`. Three space dimensions allow the triangle (`s = 3`, `ε = 1`) and the
   tetrahedron (`s = 2`, Mandelstam invariants `t_M = −1/3`, `u_M = +1/3`; `ε = 1/2`); the inscribed spheres of
   the ideal simplices in velocity space have the radii `½ ln 3` and `½ ln 2`.
2. **The levels of the tetrahedron** **[derived]** (first fitted from numbers; then derived
   exactly by a reduction with the symmetry group, `scripts/compton_groups_exact.py`, and
   independently by a characteristic polynomial with symbolic energy). The sixteen states
   decompose under the double
   group of the tetrahedron as `Γ₆ + Γ₇ + 3Γ₈` (characters `−1` on the threefold turns, `0` on the
   other classes): two two-fold and three four-fold levels,

   ```
   four-fold:  −4(s − 1)/(s + 2),   0,   4(s + 3)/(s + 2);        two-fold:  (8/(s + 2))·(s ∓ 1/√s),
   ```

   verified at forty energies to `2·10⁻¹⁴` (by reviewers at 300 energies). At `s = 2`: `−1, 0, 5`
   and `4 ∓ √2`. **Here the zero is a true four-fold level, at every energy**; it comes from the
   crossed diagram alone (the direct diagram vanishes on the four-fold levels). The four-fold
   sector is a `3 × 3` block known exactly; with `r = √s`, in the basis (kernel of the map
   "state → (`ε`, `k̂ × ε`) ⊗ spin", the `k̂ × ε` copy, the `ε` copy) its zero mode is
   `(√2(r − 1), r + 3, r − 1)/(2√(s + 3))`, purely the `k̂ × ε` copy at threshold. This is an
   algebraic fact found by computation, not an explanation: why the block is singular was not
   derived from the Feynman rules or from a symmetry. The zero modes are not the kernel of the map
   "state → (`ε`, `k̂ × ε`) ⊗ spin" (their weight in it is `(√s − 1)²/(2(s + 3))`), and their
   share of total helicity `±3/2` is `(s + 2)/(s + 3)`. The lower two-fold level transforms like
   the electron spinor itself (`Γ₆` with the usual parity conventions), the upper one like a
   spinor times a pseudoscalar (`Γ₇`); the two are the branches `∓√s` of one function.
3. **Two different read-outs.** With the read-out that gives the triangle its zero (means over
   symmetry types) the tetrahedron has `4 − √2`, `4 + √2`, `4/3` at `s = 2`: no zero, Koide's
   number `0.434`. With the read-out that gives the tetrahedron its zero (true levels) the
   triangle has none. "A massless state at the figure's own energy" is therefore **not** a
   common property of the two figures under either definition. A third read-out, one state of
   total helicity `1/2` per direction, gives zeros to both figures and to any other set of `N`
   directions (`N − 2` zero levels, the others equal to `N`), but at `s = 2` for all of them: it
   is the statement that this amplitude is a pure partial wave of angular momentum `1/2` there
   (item 4 of section 2) **[numerical]**.
4. **Koide's relation for the four-fold levels**: their moduli are in the ratio
   `(s − 1) : 0 : (s + 3)`, and Koide's relation holds at `(s + 1)² = 12`, `s = 2√3 − 1`, which is
   not the tetrahedral point (there the number is `13/18`). Taking the modulus of the negative
   level is **[assumed]**.

5. **Other dimensions** **[numerical; the formula below is fitted]**. The same construction in
   `d` space dimensions (Dirac algebra of the appropriate size, `d − 1` photon polarisations),
   `scripts/koide_bridges.py`, sections CB and CC. On the regular simplex of `N = d + 1`
   directions the most degenerate level is `−2N(s − 1)/((N − 2)s + N)` and its companion is
   `(N − 4)·2N(s − 1)/((N − 2)s + N)` (checked for `N = 4 … 7` at three energies each): **the
   zero level exists only for `N = 4`, i.e. in three space dimensions**, through the factor
   `N − 4`, whose origin is not derived. The planar triangle at `s = 3` keeps the phase `π/12`
   in every dimension (it is set by the right angle), but Koide's number of its centres is
   `5/12` for `d = 2`, `2/3` for `d = 3`, and `25/48` or `5/3` (two kinds of sectors) for
   `d = 4`: the value `2/3` and the vanishing centre occur only for `d = 3`.

## 4. Deformations: a tangent line, not the circle

The lepton point needs `t(120°) = (1 + i)·e^{iψ}` with `ψ = 0.039575` rad (`2.27°`): a motion
along the circle `|t|² = 2`. Two measures were fixed before computing: (M1) *tangency* — a shift
`δE` of the centres leaves Koide's number unchanged at first order iff `Σ (E_k − 4) δE_k = 0`;
(M2) *exactness* — Koide's number at the measured angle within `2·10⁻⁵` of `2/3`.

1. **The Pauli term** **[derived]**. With the vertices `ε̸ − (κ/2) ε̸ k̸` (absorption) and
   `ε̸′ + (κ/2) ε̸′ k̸′` (emission), `g/2 = 1 + κ` (sign checked through the Gordon identity; the
   spin-dependent part of the forward amplitude comes out as `κ²ω`). At **any** right angle in
   the rest frame and any energy

   ```
   t = e^{iπ/4}·[ √(1 + ε) + i·e·ε/√(1 + ε) ],      e = (1 − (g/2)²)/2,      t(0) = 2,
   ```

   so the Pauli term moves the symbol along the tangent to the circle `|t| = const`. This is a
   property of the right angle, not a further coincidence of `s = 3`: for `0 < u < π` the motion
   is tangent **if and only if** the angle in the rest frame is a right angle, because with
   `t = t₀ + e·F` one has `Re(t₀* F) = −ε sin²θ cos θ/w` **[by hand from the formula below]**.
   On the closed ring of three the derivative of Koide's number with respect to `κ` at `κ = 0` is
   `(s − 1)(s − 3)/(2(s + 3)²)`. The phase `45°` and the tangency have one cause: the term with
   `cos θ` drops out. At every energy and angle

   ```
   t(u; s, κ) = √w·e^{iθ/2} + (cos θ/√w)·e^{−iθ/2} + i·e·(ε sin θ/√w)·e^{iθ/2} :
   ```

   an "electric" part plus `(g/2)²` times a "magnetic" one, `t_E + (g/2)²·t_M`; at the special
   point `t_E = (3 + 5i)/4`, `t_M = (1 − i)/4`, and the centres are `e`,
   `3 − √3 − e(√3 + 1)/2`, `3 + √3 + e(√3 − 1)/2`. In the link operator the in-plane element does
   not depend on `κ` at all, the normal one depends on it only through `(g/2)²`, and the
   off-diagonal elements contain `κ` and `κ²` separately. All this follows from the published
   Born amplitudes (section 6).
2. **What vanishes at `g = 2` is a centre** **[derived]**. In the symmetry type concerned the
   `2 × 2` block has the trace `1 − (g/2)²` and the determinant `−2(g/2)²`: its levels are `±√2`
   at `g = ±2`, and a true zero level appears at `g = 0`, not at `g = 2`. (In the full matrix at
   `s = 3` the zero levels are at `g = 0`, `g = −1.2014` and `g = 8.32`; near `g = 2` the smallest
   level in modulus has a local minimum `0.018` at `κ = −0.2007`, and it is `0.146` at `κ = 0`
   **[numerical]**.) At any energy and any `κ` the block of this type is
   `(3/(s + 3))·[[−(s − 1)G, i(s − 1)g/2], [−i(s − 1)g/2, 5 − s]]`, `G = (g/2)²`, with the
   determinant `−36(s − 1)G/(s + 3)²`: a level of this doublet vanishes if and only if `g = 0`,
   and then at every energy. So at `g = 2` the tetrahedron has a true zero level at every energy
   and the triangle only at `s = 4.5386`; at `g = 0` the triangle has one at every energy and the
   tetrahedron has none at the energies tried. At another energy the
   centre is `3[(3 − s) + e(s − 1)]/(s + 3)`; it vanishes where `(g/2)²(s − 1) = 5 − s`, so even
   for the centre "`g = 2`" is tied to `s = 3`. On the tetrahedron the
   true zero level does leave zero at first order in `κ`, with the slope
   `−4(s − 1)(s + 7)/((s + 2)(s + 3))` **[derived]**. The
   decomposition "electric part + `(g/2)²` × magnetic part" of item 1 does not extend to the
   tetrahedron: its levels are not functions of `(g/2)²` alone.
3. **Signs.** For `g > 2` the centre that vanishes at `g = 2` is negative. With the sign kept
   (a negative `√m`) Koide's number is unchanged at first order on both sides; read through the
   masses it changes at first order for `g > 2` (one-sided derivative `−4/9`). The statement "the
   anomalous moment turns the ring without spoiling Koide's relation at first order" holds for
   `g < 2`, or with a signed root.
4. **Several deformations share the tangent** **[numerical]**: the Pauli term, the "echo"
   `H + εH²` (the centres shift by `E² + 2`, and `Σ E³ = 108` makes the functional vanish), a spin
   rotation on each link, and a common phase on each link. Not tangent: a change of energy
   (`dQ/ds = 1/18`) and `H + εH³`. The echo is tangent to the circle at the ideal point only: on
   the circle the functional is `12(√2 cos 3δ − 1)`.
5. **None of them reaches the lepton point** **[numerical]**. Every motion along the tangent,
   `t = (1 + i)(1 + iτ)`, gives Koide's number `2/3 + τ²/3`; at the measured angle this is
   `+5.2·10⁻⁴` (about a hundred standard errors) for the Pauli term (`κ = −0.0826`) and for the
   echo (`ε = 0.0494`) alike. A spin rotation gives `−1.6·10⁻³`; the echo series `H/(1 − εH)`
   `+6.7·10⁻³`; `H + εH² + ε²` is exact through second order and gives `−1.3·10⁻⁴`. Only a common
   phase `ψ` on the links follows the circle exactly, and nothing here produces it. Keeping the
   balance of item 7 of section 2 would turn any tangent step into an arc, but that balance *is*
   Koide's relation, and the angle stays free.
6. **Fits, for the record.** With the energy re-tuned as well, the three measured masses are
   reproduced at `s = 2.99092`, `κ = −0.07955 ± 0.00004` (the error is that of the τ mass only)
   on the branch with three positive centres near the ideal; a second solution exists at
   `s = 3.6535`, `κ = −0.1962` (negative lightest centre), and each has a mirror `κ → −2 − κ`.
   Two numbers fitted by two parameters carry no information. The QED value `+α/2π = +0.00116`
   is seventy times smaller and of the other sign, and second-order statements in `κ` depend on
   the model: the Pauli term is only one completion of `g ≠ 2`.
7. **A remark, not a result.** The fitted `κ` lies `0.6` standard errors from `−1/(4π)`. A family
   of 129 simple constants, fixed before the control was computed but *after* the coincidence
   had been seen, gives a chance of `2 %` for so close a match. Taken literally it predicts
   `m_τ = 1776.984` MeV and requires Koide's relation to fail by `9·10⁻⁷`; if Koide's relation is
   exact it is excluded. We attach no meaning to it.
8. **One internal state per direction: a disc, and Koide's circle as a curve of states**
   **[numerical; algebra by hand]**. For a ring with the same internal state `v` on every
   direction (Bloch vector `n` in the basis "up, normal", "down, in-plane") the link is

   ```
   t_v = (1 + i)(1 + z),      z = (n_z − i n_y)/2,      on-site term 2,
   ```

   and the levels are true eigenvalues of a `3 × 3` matrix. Pure states fill the disc
   `|z| ≤ 1/2`; Koide's relation holds on the curve `n_z = −(n_y² + n_z²)/4` through the two
   equal-weight states, and the measured triple is the point `n = (0.99686, −0.07913, −0.00157)`
   of it, `4.54°` from the equal-weight state: two parameters of the state for two numbers, so
   reaching it means nothing. A rigid rotation of the state about a fixed axis is tangent only
   for the axes `(cos a, 0, sin a)`, with the defect
   `|1 + z|² − 1 = sin a (cos a + ½ sin a)(1 − cos ω) − (sin⁴a/4)(1 − cos ω)²`: never
   identically zero. The axis with `tan a = −2` has second-order contact with Koide's circle
   (`−8·10⁻⁷` at the measured angle), but it is fitted by that very requirement.
9. **The state that one act reproduces: an exceptional point** **[derived for the eigenvalue;
   numerical for the rest]**. At the special point the link operator is a Jordan block (item 9 of
   section 2): it has exactly **one** eigenvector, the equal-weight state `(1, 1)/√2`, and the
   ring built on that state is the ideal one. A perturbation `δA` splits the double eigenvalue
   `λ₀ = 1 + i` by a square root,

   ```
   λ = λ₀ ± √(λ₀·m) + ½ Tr δA,      m = ⟨w| δA |v⟩,      v = (1, 1)/√2,   w = (1, −1)/√2 :
   ```

   only one matrix element of the perturbation matters at leading order. For the Pauli term
   `m/λ₀ = −κ − κ²/2 − iκ²/4`: for `κ > 0` the two self-reproducing states move along the tangent
   by `±√κ`; for `κ < 0` they move radially. A change of energy does the same with
   `√((s − 3)/6)` for `s > 3`. **With Schwinger's value `κ = α/2π`** (no free parameter) the two
   rings have the phases `0.22828` and `0.29648` and Koide's numbers `2/3 + 3.8·10⁻⁴` and
   `2/3 + 3.9·10⁻⁴`: against the measured `0.22222` and `2/3 − (2 ± 5)·10⁻⁶` this is **not** a
   hit (the phase is off by `0.0061`, Koide's number by `76` standard errors). The measured
   phase would need `κ = 1.40·(α/2π)`, i.e. `m/λ₀ = −0.675·(α/π)`, and the motion is again close
   to the tangent (`+5.4·10⁻⁴`). What this item does show is a scale: on this read-out a
   correction of relative size `α/2π ≈ 0.0012` turns the ring by `√(α/2π) = 0.034` rad, the
   order of the missing `0.0396` rad. That the eigenvector of the link operator is the state to
   use is one more **[assumed]** reading, and the closeness of the two numbers was noticed after
   the missing turn was known.
10. **The full one-loop correction** **[numerical; from published formulas]**. The complete
   virtual correction of order `α` to the link operator was evaluated from the one-loop helicity
   amplitudes of Denner and Dittmaier (arXiv:hep-ph/9805443), transcribed twice independently
   and checked against tree-level unitarity (all sixteen elements, `10⁻¹⁵`), the infrared
   factorisation, crossing and the low-energy limit of the Hermitian part. With
   `T = T₀ + (α/π)T₁` the decisive element is `m₁/λ₀ = −0.3218 − 0.0122i`, independent of the
   photon mass (the Pauli-term model gave `−0.5`; the measured phase would need about
   `−0.675`). The two self-reproducing states then give the phases `0.2350` and `0.2896`
   against the measured `0.2222`: **no hit** (the pre-registered window was `0.001`). The
   absorptive part, fixed by unitarity and computable from the tree amplitude alone
   (`scripts/koide_bridges.py`, section BT), contributes `−0.0506 − 0.0180i`. Caveats: the
   dispersive part rests on one published source; one-loop gauge invariance could not be tested;
   the module is not in this repository.

## 5. What is not obtained

* **The measured phase.** Besides the deformations of section 4: the hexagon of two triangles
  has the centres `6 ± (12/5)√3, ±(6/5)√3, ±(2/5)√3` and no lepton triple (the positive triple
  has `0.646`); the continuum of all directions has no Koide triple (`c_{±1/2} = 4 − 4/√3,
  4/√3 − 2`; `c_{±3/2} = ∓(9 − 5√3)`); on the tetrahedron the two non-zero four-fold levels are in
  the ratio `5` at `s = 2`, the ideal needs `2 + √3 = 3.732`, the leptons have
  `√(m_τ/m_μ) = 4.101` together with a non-zero electron mass.
* **The reading as masses.** That a finite set of directions, the centres rather than the levels,
  one mirror block, and `√m` should be used is assumed. Three generic directions at `s = 3` give
  nothing recognisable.
* **Beyond tree level.** Loop corrections were not computed. For the centres their natural
  size, `α/π`, is seventeen times smaller than the required turn; for the read-out of item 9 of
  section 4 it is `√(α/π)`, the order of the turn itself; the one-loop matrix element has now
  been computed (item 10 of section 4) and does not give the measured phase. Two-loop terms
  would change the phase by a few `10⁻⁴`. For the exact
  relations the relevant scale is the precision of Koide's number, `5·10⁻⁶`: a relative change
  `δ` of the forward amplitude against the links moves Koide's number by `−(2/3)δ`, so a
  correction of the size `α/π` would move it by about three hundred standard errors.
  `T(0) = 2·𝟙` is a tree-level statement.
* **Derivations.** The closed forms are exact identities checked by computer algebra, not
  derived by hand. The origin of the tetrahedron's zero level is not explained: the exact form
  of its block (section 3) restates the fact, it does not derive it.
* **Novelty.** See section 6: the ideal circulant, the angle of the turn and the incompatibility
  of the two exact fractions are in the literature.

## 6. Related work

From a literature review made after the results above (five lines of search, essentially arXiv
only). Every statement attributed to a source below was read in the source and checked against it
by a second reader; the three marked † by a third. What a source does not itself say is marked
"ours".

* **The ideal circulant is Brannen's** †. C. Brannen, "Spin path integrals and generations",
  arXiv:1006.3114 (Found. Phys. 40 (2010) 1681): a circulant with the off-diagonal entries
  `(1/√2)·e^{iπ/12}·e^{2πig/3}` (eq. 29), built from products of spin-`1/2` projection operators
  along three perpendicular axes, with eigenvalues in the ratio `1 : (2 − √3) : 0` (eq. 47). The
  product `Z X Y Z` carries the geometric phase `π/4` (eq. 17) and the cube of the entry is
  `(1 + i)/4`, so `π/12` is one third of that phase (ours: the paper does not put it so). Up to
  scale this is the matrix of the ideal ring of section 2 (`(3 − √3)/(3 + √3) = 2 − √3`; ours:
  Koide's number of the three eigenvalues is `2/3`). In that paper the eigenvalues appear in the
  long-time limit of a propagator and are not read as square roots of masses; for the charged
  leptons it quotes Rosen's formula with `2/9` in place of `π/12`, for the neutrinos
  `π/12 + 2/9`, and it gives no derivation of `2/9`. There is no scattering amplitude or magnetic
  moment in it. What is ours is only that the same matrix comes out of the tree-level Compton
  amplitude at `s = 3m²`.
* **The turn is Koide's `ε`** †. Y. Koide, arXiv:0706.2534, eq. (3.6): `ξ_e = π/4 − ε` with
  `ε = 2.2676°` (also hep-ph/0605074, eq. 2.9). In our notation `ξ = δ + π/6`, so
  `ε = π/12 − δ` is the angle `ψ` of section 4, and `ξ = π/4` is the configuration with one
  vanishing root (ours: the papers give `ε` no such meaning). On the relation
  `ξ_e = π/6 + 2/9` the paper says that "at present, there is no reason" for it; hep-ph/0605074
  notes that in Koide's own and in Brannen's circulant matrix the constraint that gives Koide's
  relation "has been assumed (not derived)".
* **The incompatibility of the two exact fractions** † (section 6 of our paper, marked "known in
  outline" there, without this reference): P. Żenczykowski, arXiv:1210.4125, gives
  `δ_L = 0.2222324` and the predictions `m_τ = 1776.9689` MeV (Koide's relation exact) and
  `1776.9664` MeV (`δ_L = 2/9`), which are "mutually incompatible". Our `1776.9690` and
  `1776.9665` are the same two numbers with the current electron and muon masses. The paper
  proposes no mechanism. (A search snippet, which we could not verify because the document did
  not open, attributes a similar remark to Brannen's notes of 2006.)
* **The Born amplitude with an anomalous moment is published.** Babusci, Giordano, L'vov, Matone,
  Nathan, arXiv:hep-ph/9803347, eqs. (4.3)–(4.4): six invariant amplitudes with pole residues
  `r₃ = r₅ = κ² + 2κ`, `r₄ = κ²`, … (unit charge). It follows [our inference, confirmed by three
  independent computations] that for spin along the normal the in-plane-polarisation amplitude
  does not depend on `κ` and the normal-polarisation one contains `κ` only through
  `κ² + 2κ = (g/2)² − 1`: item 1 of section 4. Their eq. (4.31a), the Born part of the
  unpolarised cross-section (called Powell's cross-section elsewhere, e.g. arXiv:hep-ph/0212124),
  agrees identically with the sum of our sixteen squared amplitudes, odd powers of `κ` included,
  which fixes the sign of `κ`. (An audit checker compared the same polynomial term by term
  with the formula printed as eq. 4.32 of arXiv:hep-ph/9501384; Powell's original paper was
  not consulted.) The forward amplitude `2 ± κ²ω` is the Born forward amplitude of
  the Dirac + Pauli vertex, a constant plus a spin term linear in the energy at every energy
  (arXiv:hep-ph/9805434, eq. 2.8); its low-energy limit is the theorem of Low and of Gell-Mann
  and Goldberger. The paper does not mention `g = 2`.
* **Model dependence.** Identifying the pole terms with "the Born contribution" is "not a unique
  choice" (arXiv:1203.6834, after eq. 2.4); Born terms built from different on-shell-equivalent
  vertices "differ among each other through regular terms" (arXiv:nucl-th/9605030, Sect. IV).
  Hence (ours) the `κ`-dependent statements of section 4 are those of the Dirac + Pauli vertex
  without contact terms, not of "a particle with `g ≠ 2`" in general.
* **`g = 2` at tree level.** In the sources read, `g = 2` is special in Compton scattering
  through identities valid at all energies, through limits, or through energy integrals (for
  example arXiv:1204.1064: the helicity-odd forward amplitude is proportional to `(g − 2)²`),
  never through a zero at one finite energy. Our vanishing centre involves a different
  combination, `(g/2)² − 1`.
* **A right angle in the rest frame** is known in Compton polarimetry: the longitudinal
  asymmetry "becomes negative below 9.1 GeV, corresponding to scattering angles smaller than
  90° in the electron rest frame" (arXiv:physics/0009047, Sect. 2).
* **Negative anomalous moments.** A light pseudoscalar with Yukawa coupling `y` gives
  `κ = −(y²/16π²)·h`, `h → 1` for a massless boson (arXiv:1708.00443, eqs. 37–38): `κ ≈ −0.08`
  would need `y²/4π ≈ 1` (ours). Binding lowers `g`: Breit's formula
  `g = (2/3)(1 + 2√(1 − (Zα)²))` (arXiv:1007.1176, eq. 14) gives `(g − 2)/2 = −0.08` at
  `Zα ≈ 0.48` (ours). Neither is parameter-free, and neither is proposed here as a mechanism.

* **Exceptional points.** The square-root splitting of a defective (Jordan-block) operator under
  a perturbation is standard (W. D. Heiss, "The physics of exceptional points",
  arXiv:1210.7536), and defective Jones matrices are known in polarisation optics. Three generic
  queries, read at the level of search results only, showed nothing that connects exceptional
  points with Compton scattering or with Koide's relation.

**Not found** (a limited search; not a claim of novelty): a derivation of `2/9`; any link between
Koide's relation or Brannen's phase and Compton scattering, another amplitude or `g = 2`; a
source singling out `s = 3m²` or `s = 2m²`; transversity amplitudes for `γ e → γ e`, or a
scattering matrix restricted to a few directions. The search covered arXiv listings and full
texts of about fifty papers; INSPIRE and journals were not searched. The originals of Low, of
Gell-Mann and Goldberger, of Powell, of Breit, Brannen's 2006 note, Rosen's 2007 paper, Koide's
papers of 1982–83, Weinberg's 1970 lectures and Ferrara–Porrati–Telegdi (1992) could not be
opened; they are known here through secondary sources only.

## 7. Reproducing

```
python3 scripts/koide_bridges.py            # sections BJ – BQ (double precision)
python3 scripts/compton_ring_symbolic.py    # the planar closed forms as exact identities (about a minute)
python3 -B scripts/compton_groups_exact.py  # symmetry types, triangle and tetrahedron, exactly (half a minute)
lake build && bash scripts/check_forbidden.sh
```

Sections: BJ, BK (the ring from the amplitudes), BL (the symbol), BM (the tetrahedron), BN (the
Pauli term), BO (the tangent line), BP (the balance), BQ (the statements corrected after the
audit, recomputed), BR (the refinements added by the second round of the audit), BS (rings with
one internal state; the exceptional point). The hypotheses were written down before each computation in
`docs/PREDICTIONS.md`, records 71–79 (in Russian), including the expectations that turned out
wrong and the corrections made after the audit.

## 8. Lean statements and what they certify

**The amplitude itself, from the Feynman rules** — `FHQM/ComptonExact.lean` (tests in
`FHQMTest/ComptonExact.lean`). Dirac matrices, unnormalised spinors, polarisation vectors and the
two pole terms are defined in Lean, and the link operator between the photon directions `0°` and
`120°` at `s = 3m²` is computed from them: it equals `((1 + i)/2)·[[3, −1], [1, 1]]` and is a
Jordan block (`link_matrix`, `link_jordan_feynman`; `√3` enters as a number `t` with `t² = 3`).
The same module proves, on the closed forms of the link operator, the discriminant identity and the
defectiveness along `ε·tan(θ/2) = 1` for every energy (`link_discriminant`, `link_jordan`), and
that the `Γ₈` block of the tetrahedron is singular at every energy with the levels
`−4(s − 1), 0, 4(s + 3)` over `s + 2` (`gamma8_det`, `gamma8_charpoly`). For the last two the
closed forms come from computer algebra; Lean checks the algebra.

The remaining statements are in `FHQM/KoideCompton.lean` (tests in `FHQMTest/KoideCompton.lean`).
They are arithmetic or algebra on the closed forms above; none contains a Dirac matrix or an
amplitude.

| statement | what it is |
|---|---|
| `half_wave_point`, `half_wave_unique` | the two brackets of `Re t` are proportional iff `s = 3` (or `s = 0`) |
| `closed_ring_zero_level`, `closed_ring_koide_factor` | algebra of item 6 of section 2 |
| `symbol_special_point`, `act_zero_level` | the closed form at `s = 3`, `120°` gives `1 + i`; `2 + 2√2 cos(3π/4) = 0` |
| `odd_ring_zero_three`, `odd_ring_zero_five` | the sum of item 8 for `n = 3` and `n = 5` only |
| `ring_levels_sums`, `koide_balance` | item 7 of section 2 |
| `ideal_centres_koide`, `schannel_levels_koide`, `schannel_koide_point` | Koide's number of `3 + √3, 0, 3 − √3` is `2/3`; of `0, N(1 − a), N(1 + a)` it is `(1 + a²)/2`, equal to `2/3` iff `a² = 1/3` |
| `act_link_double_root`, `link_discriminant_factor` | the characteristic polynomial of `[[3, −1], [1, 1]]`; `a² − b² = (a − b)(a + b)` |
| `act_spin_phase`, `act_piece_area` | `tan 60°/√3 = tan 45°`; `π − π/2 − π/3 = π/6` |
| `simplex_right_angle` | item 1 of section 3 |
| `tetra_special_levels`, `tetra_levels_trace`, `tetra_levels_square_sum`, `tetra_koide_moduli`, `tetra_koide_point` | consistency of the fitted levels with the trace (every energy) and with the sum of squares (at `s = 2`); the Koide condition for `(s − 1, 0, s + 3)` |
| `pauli_zero_level`, `pauli_block_det`, `pauli_tangent`, `pauli_koide_shift`, `electric_magnetic_split` | roots of the half-trace `(1 − (1 + κ)²)/2`; the product of the two levels of that block is `−2(g/2)²`; algebra of the tangent |
| `tangency_pauli`, `tangency_echo`, `tangency_cube_fails`, `tangent_line_koide`, `spin_rotation_koide` | the functional of measure M1 for the listed shifts; Koide's number along the tangent |
| `link_hermitian_part`, `helicity_half_wave` | half-trace `s − 3` and determinant `−4(s − 1)` of `K(s)`; the two brackets of the helicity-`1/2` amplitude coincide iff `s = 2` |
| `pauli_tangent_slope`, `one_channel_circular_koide` | `(s − 1)(s − 3)/(2(s + 3)²) = 0` iff `s = 3` (for `s > 1`); Koide's number of `0, 3 ∓ √3/2` is `13/24` |
| `bloch_koide_curve`, `osculating_axis_defect` | `(1 + n_z/2)² + (n_y/2)² = 1` iff `n_z = −(n_y² + n_z²)/4`; the defect of the fitted axis is `−(4/25)(1 − cos ω)²` |
| `ring_centres_any_energy`, `pauli_block_any_energy` | the closed form of the three centres at any energy; the determinant `−4(s − 1)(g/2)²` of the bracket of the type-`3/2` block |
| `simplex_zero_level` | `(N − 4)·2N(s − 1)/((N − 2)s + N) = 0` iff `N = 4` (for `N > 2`, `s > 1`) |
| `exceptional_point_char`, `pauli_exceptional_element`, `link_discriminant_energy` | the characteristic polynomial of a perturbed Jordan block; `m/λ₀ = −κ − κ²/2 − iκ²/4`; `(w − 1)² − sin²θ = 3(3s − 1)(s − 3)/(s + 3)²` at `120°` |
