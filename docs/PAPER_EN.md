---
title: "The Koide relation as a figure of Compton kinematics: a geometric reading, a rigidity statement, and machine-checked identities"
author: "Oleksandr Zhovnirovych (alex@zhovnir.com)"
date: "Draft, November 2026"
---

## Abstract

The charged-lepton masses satisfy Koide's relation $Q = 2/3$ and Brannen's phase $\delta = 2/9$ rad
to about $10^{-5}$. We do not derive either number. We show that the figure these two numbers
describe — one line of the hyperbolic plane seen from the three vertices of an ideal triangle — is
the kinematic diagram of Compton scattering of a photon whose energy equals the electron's rest
energy; that a right angle in the rest frame is a third of a turn about the centre of mass for
three generations only; that each mass is a product of two shares and Koide's relation is the
statement that the shares are uncorrelated; and that the ideal configuration has a massless
electron which only a rigid turn can make massive without spoiling Koide's relation. We then
quantify the fact that the two fractions cannot both be exact, give the $\tau$-mass values that
discriminate the alternatives, and report about a hundred candidate origins for the phase that were
fixed in advance and failed, with estimates of how often such searches succeed by chance. The exact
statements are formalised in Lean 4 with Mathlib.

Each claim below is marked **known**, **ours** (not found elsewhere in a limited search — this is
not a claim of novelty), or **observation** (a numerical agreement without a derivation).

## 1. Introduction

**Known.** With Brannen's parametrisation

$$\sqrt{m_k} = a\,\bigl(1 + r\cos(\delta + 2\pi k/3)\bigr),\qquad k = 0, 1, 2,$$

one has $Q = \sum m / (\sum\sqrt m)^2 = (1 + r^2/2)/3$, so Koide's relation $Q = 2/3$ is
$r = \sqrt2$. With $m_e = 0.51099895$, $m_\mu = 105.6583755$, $m_\tau = 1776.93 \pm 0.09$ MeV,

| quantity | value | simple value | difference |
|---|---|---|---|
| $Q$ | $0.6666645$ | $2/3$ | $-0.4\sigma$ |
| $\delta$ | $0.2222248 \pm 0.0000063$ | $2/9$ | $+0.4\sigma$ |

Both errors come from $m_\tau$. Foot read $Q = 2/3$ as an angle of $45^\circ$ between
$(\sqrt{m_e}, \sqrt{m_\mu}, \sqrt{m_\tau})$ and $(1, 1, 1)$. For running masses both relations fail
($Q = 0.66782$, $\delta = 0.22113$ at $M_Z$); Sumino proposed a family gauge symmetry that cancels
the QED correction to $Q$. No accepted derivation of either number exists.

**What is claimed here.** Sections 2–5 give exact geometric and kinematic statements; they hold for
any value of the phase and therefore explain the structure, not the number $2/9$. Section 6 is
arithmetic on measured masses. Section 7 is a record of failures. Nothing in this paper predicts a
new particle or derives a mass.

## 2. One line seen from three ideal points

**Ours** (the product form; the hyperbolic setting of velocity space is standard).

Use the hyperboloid model with $\langle u, w\rangle = -u_0w_0 + u_1w_1 + u_2w_2$. An ideal point in
the direction $a$ is the null vector $v(a) = (1, \cos a, \sin a)$. A line at distance $p$ from the
centre, with its perpendicular pointing in the direction $\varphi$, has the unit normal
$n = (\sinh p, \cosh p\cos\varphi, \cosh p\sin\varphi)$, and

$$\langle v(a), n\rangle = -\sinh p + \cosh p\,\cos(a - \varphi).$$

Take the vertices of an ideal triangle, $a_k = 2\pi k/3$. With $\sinh p = 1$, i.e.
$p = \ln(1 + \sqrt2)$, the three products are, up to an overall sign, Brannen's
$1 + \sqrt2\cos(\delta + 2\pi k/3)$. So:

* Koide's relation is the distance of the line from the centre, $C = \ln(1+\sqrt2) = 0.881374$.
  This is the inradius of an ideal square.
* The phase is the direction of the line.
* The inradius of the ideal triangle itself is $\tfrac12\ln 3 = 0.549306$, i.e. $\tanh r = 1/2$.
* When the line passes through a vertex, the corresponding root vanishes: this happens at
  $\delta = \pi/12$, and the roots are $0 : (3-\sqrt3)/2 : (3+\sqrt3)/2$. The measured line misses
  the vertex by $\pi/12 - \delta = 0.039575$ rad $= 2.2675^\circ$.

## 3. The figure as Compton kinematics

**Known:** Compton's formula. **Ours:** the identification with the lepton figure and the
statement about three.

Let a photon of energy $\varepsilon$ (in units of $mc^2$) scatter on an electron at rest through
the angle $\theta$; then $\varepsilon' = \varepsilon / (1 + \varepsilon(1 - \cos\theta))$. The
velocity space of the electron is the hyperbolic plane.

1. *Recoil circle.* The recoil velocities for all $\theta$ lie on a circle through the rest point,
   centred at the centre-of-mass velocity, with $\tanh(\text{radius}) = \varepsilon/(1+\varepsilon)$.
   For $\varepsilon = 1$ the radius is $\tfrac12\ln 3$: the incircle of the ideal triangle.
2. *The triangle.* For $\varepsilon = 1$ the three photon rays — incoming, and scattered through
   $\pm 90^\circ$ — are the vertices of an ideal triangle, and the three electron states (before;
   after, left; after, right) are the points where its incircle touches the sides. Seen from the
   centre of mass they are $120^\circ$ apart; the distance between two of them is $2\ln\phi$,
   with $\phi$ the golden ratio.
3. *Why three.* Let the energy $\varepsilon_n = \cos(\pi/n)/(1 - \cos(\pi/n))$ make the recoil
   circle the incircle of an ideal $n$-gon. The step of $1/n$ of a turn about the centre of mass is
   a right angle in the rest frame only if $x = \cos(\pi/n)$ satisfies $2x^2 - 1 = -x$, whose
   positive root is $x = 1/2$: $n = 3$, $\varepsilon = 1$. For $n = 4, 5, 6$ the rest-frame angles
   are $45^\circ$, $26.57^\circ$, $17.59^\circ$.
4. *The square.* For $\varepsilon = 1$ the photon rays at $0^\circ, 90^\circ, 180^\circ, 270^\circ$
   in the centre-of-mass frame are the rest-frame directions $0^\circ, 60^\circ, 180^\circ, -60^\circ$.
   They form an ideal square whose inradius is $C = \ln(1+\sqrt2)$, Koide's distance.
5. *The ideal lepton line.* The side of that square which starts at the incoming photon, seen from
   the three rays of the triangle, gives the roots $0 : (3-\sqrt3)/2 : (3+\sqrt3)/2$ — Koide's
   number $2/3$, phase $\pi/12$, a massless electron, the zero root belonging to the incoming
   photon. Turning this side about the centre by $0.039575$ rad gives $0.040347, 0.580215, 2.379437$
   against the measured $0.040350, 0.580217, 2.379433$ (roots in units of their mean).
6. *Repetition.* After a right-angle scattering at $\varepsilon = 1$ the scattered photon again
   has energy $mc^2$ in the frame of the recoiled electron, so the act can be repeated. If each
   new act uses the photon just created, the electron returns to rest after exactly three acts,
   having gone round the triangle of contact points; its axes are turned by the Wigner angle
   $3\arctan(3/4) - \pi/2 = 0.359707$ rad per round. Using the opposite rule the path is a
   horocycle and never closes.

None of this fixes the phase: every statement of this section holds for any direction of the line.

## 4. Koide's relation as independence of two shares

**Ours.**

A line of the hyperbolic plane has two ends, null vectors $n_+$ and $n_-$. For the three vertices
$v_k$ define the shares

$$p^{L}_k = \frac{\langle v_k, n_+\rangle}{\sum_j \langle v_j, n_+\rangle},\qquad
  p^{R}_k = \frac{\langle v_k, n_-\rangle}{\sum_j \langle v_j, n_-\rangle}.$$

Then, with the roots normalised to unit mean, $x_k^2 = 18\,p^L_k\,p^R_k$ exactly on Koide's circle
(the identity behind it is $2(1-c)(1-s) = (1-c-s)^2$ for $c^2 + s^2 = 1$). Let $\chi$ be the angle
between the two ends seen from the centre. The probability that the two shares fall on the same
generation, $\sum_k p^L_k p^R_k$, equals $1/3$ — the value for uncorrelated shares — exactly when
$\chi = 90^\circ$, and this is exactly when $Q = 2/3$:

| $\chi$ | same generation | $Q$ |
|---|---|---|
| $60^\circ$ | $0.416667$ | $0.555556$ |
| $90^\circ$ | $0.333333$ | $0.666667$ |
| $105^\circ$ | $0.290197$ | $0.783066$ |

For the leptons $p^L = (0.00026, 0.48845, 0.51129)$ and $p^R = (0.34652, 0.03829, 0.61519)$ for
$(e, \mu, \tau)$: the electron is light because it is almost absent from one of the two shares.
For $N$ vertices the same statement reads $Q = 2/N$, but only for signed roots when $N \ge 4$.

## 5. Rigidity: what can make the electron massive

**Ours.**

Start from the ideal triple $0 : (3-\sqrt3)/2 : (3+\sqrt3)/2$ and give the electron its measured
root by a one-parameter deformation; then read off Koide's number (measured $0.666664$; the
distances below are in units of the tolerance $10^{-5}$ fixed for this check).

| deformation | Koide's number | distance from $2/3$ |
|---|---|---|
| rigid turn of both ends of the line | $0.666667$ | $0$ |
| turn of one end only | $0.653488$ | $1318\sigma$ |
| the same addition to every root | $0.640309$ | $2636\sigma$ |
| the same addition to every mass | $0.648673$ | $1799\sigma$ |
| one generation singled out | $0.639086$ | $2758\sigma$ |
| turn of the other end; corrections proportional to the mass | — | the electron stays massless |

Only the rigid turn keeps Koide's relation. The ideal configuration with a massless electron and a
radiatively generated mass is the setting of Arkani-Hamed, Cheng and Hall; what we add is that,
within this figure, the breaking must be a pure rotation by $\pi/12 - \delta$. What produces the
rotation is not found.

## 6. The two fractions cannot both be exact

**Known** in outline; the numbers are ours.

If $Q = 2/3$ exactly, the phase follows from $m_\mu/m_e$ alone:
$\delta = 0.222222047 \pm 4\cdot10^{-10}$, which differs from $2/9$ by $1.75\cdot10^{-7}$.
Conversely, taking $\delta = 2/9$ as a given constant together with $Q = 2/3$ fixes the ratios:

| ratio | predicted | measured | difference |
|---|---|---|---|
| $m_\mu/m_e$ | $206.7703160$ | $206.7682830 \pm 0.0000045$ | $+9.8\cdot10^{-6}$, 452 errors |
| $m_\tau/m_e$ | $3477.473$ | $3477.37 \pm 0.18$ | $0.6$ errors |
| $m_\tau/m_\mu$ | $16.81805$ | $16.81769 \pm 0.00085$ | $0.4$ errors |

Both fractions would be exact if the electron were $5.0$ eV lighter or the muon $1.04$ keV heavier.
With $\delta = 2/9$ exact and $Q$ free, $Q - 2/3 = -1.4\cdot10^{-7}$.

**Observation.** The required relative shift is $-1.8223(41)\,(\alpha/\pi)^2$. Of twenty forms
fixed in advance, $-(1 + \pi^2/12)(\alpha/\pi)^2$ fits at $0.05\sigma$; in a crude model a fit this
close occurs by chance in about $1\,\%$ of cases. We know no origin for this coefficient.

**A test.** With the electron and muon masses fixed, the three readings predict

| reading | $m_\tau$, MeV |
|---|---|
| Koide's relation exact | $1776.9690$ |
| $3\delta = Q$ (self-consistent) | $1776.9670$ |
| $\delta = 2/9$ exact | $1776.9665$ |

The outer two differ by $2.5$ keV; the present error is $90$ keV, so about a hundredfold
improvement is needed.

## 7. Negative results

**Ours.** Every hypothesis was written down, with its tolerance, before the computation, and
committed first (a dated pre-registration log of sixty-three entries, kept in Russian in the
`working-notes` branch of the repository).

* About a hundred geometric and physical candidates for the phase failed: areas, angles and
  lengths of the figure, the Wigner turn of the process, entropies of the shares, the mean act
  weighted by the Klein–Nishina cross-section, polarised scattering, chirality shares, growth rules
  $a_{n+1} = a_n + k\,a_{n-1}$ (the leptons need $k = 1.412005$; $k = \sqrt2$ misses by 27 errors),
  the golden ratio ($\sqrt{\det} \approx \phi^{-3}$ misses by $3.1\sigma$).
* *Control of the method.* A pool of 146 numbers produced by the process comes as close to
  $11\,\%$ of randomly chosen foreign angles as it does to the measured one. With a list of twelve
  radiative-size corrections, $41\,\%$ of random "simple values" obtain a hit. Near misses at this
  level therefore carry no weight.
* No second instance of the angle $2/9$ was found in quarks or neutrinos.
* An exact $2/9$ rad cannot arise from any mechanism in which the $\sqrt{m_k}$ are roots of a
  polynomial with algebraic coefficients (conditional on the Lindemann–Weierstrass theorem).

## 8. Formal verification and reproducibility

The exact statements are formalised in Lean 4 with Mathlib in thirty-six modules
(`FHQM/Koide*.lean`), without `sorry`, added axioms or `native_decide`; each has a test file that
restates the theorems and prints their axioms. Examples from `FHQM/KoideCompton.lean`:
`compton_formula`, `compton_circle`, `compton_unit_photon`, `half_speed_aberration`,
`right_angle_third_turn` (the equation $2x^2 - 1 = -x$ and its root $1/2$), `silver_balance`,
`silver_root`, `silver_recoil`, `creation_closes`, `creation_horocycle`, `left_right_product`,
`chirality_shares`. All numbers in this paper are printed by `scripts/koide_bridges.py`.

The figures are generated by the same script (`--svg-rule`, `--svg-compton`); the PDF is built
by `scripts/build_paper.sh`.

## 9. Discussion

The structure of the lepton figure — three, the half that makes Koide's relation, and the ideal
with a massless electron — has a kinematic reading in which nothing is adjusted. The phase does
not: it behaves as a separate constant, simple only when read as $3\delta = 2/3$. Whether Koide's
relation, the phase, or both with a small correction are exact is an experimental question for the
$\tau$ mass.

## References

* Y. Koide, Lett. Nuovo Cim. 34 (1982) 201; Phys. Lett. B 120 (1983) 161.
* C. Brannen, "The lepton masses" (2006, unpublished note).
* R. Foot, arXiv:hep-ph/9402242.
* A. Rivero, A. Gsponer, arXiv:hep-ph/0505220.
* Y. Sumino, arXiv:0812.2090, arXiv:0812.2103.
* N. Arkani-Hamed, H.-C. Cheng, L. J. Hall, arXiv:hep-ph/9512302.
* J. Kocik, arXiv:1201.2067.
* I. Alikhanov, arXiv:2601.18781.
* Running masses at $M_Z$: arXiv:2009.04851.
* Particle Data Group, Review of Particle Physics 2024.
