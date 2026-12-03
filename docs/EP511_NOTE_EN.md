# A line of exceptional points in tree-level Compton scattering, and the 511 keV / 90° point

*Short note, December 2026. Status labels: **[Lean]** machine-checked in this repository;
**[exact]** derived and checked by computer algebra; **[numerical]**; **[literature]** from search
results only. Nothing here concerns lepton masses.*

## Claim

Take tree-level Compton scattering `γ e → γ e` (`m = 1`), electron spin quantised along the normal
to the scattering plane, photon polarisations normal (`N`) and in-plane (`P`). Reflection in the
plane splits the `4 × 4` helicity matrix into two mirror `2 × 2` blocks; one block connects
`(spin up, N)` and `(spin down, P)` **[exact]**. Turn the outgoing states back by the scattering angle
about the normal (the frame that co-rotates with the photon) and call the result `A`:

```
A(u; s) = diag(e^{iu/2}, e^{−iu/2}) · T_block(0 → u; s).
```

1. **Line of exceptional points [exact; Lean for the discriminant].** In the rest frame of the
   initial electron, with photon energy `ε = ω/m` and scattering angle `θ`, `A` has a double
   eigenvalue exactly on the curve

   ```
   ε · tan(θ/2) = 1      ( equivalently  w − 1 = sin θ,  w = ω/ω′ ),
   ```

   and there it is **not diagonalisable** (a Jordan block) for every `ε > 0`, `0 < θ < π`.
   Lean: `FHQM/ComptonExact.lean`, `link_discriminant`, `link_jordan`.
2. **The 511 keV point [Lean].** At `ε = 1` (photon energy equal to the electron mass, i.e. an
   annihilation photon) the curve gives `θ = 90°` (`120°` in the centre-of-mass frame; scattered
   photon `255.5 keV`), and, starting from the Feynman rules (gamma matrices, spinors, both pole
   terms),

   ```
   A = ((1 + i)/2) · [[3, −1], [1, 1]],      (A − (1 + i))² = 0,   A ≠ (1 + i)·1 .
   ```

   Lean: `link_matrix`, `link_jordan_feynman` (no `sorry`, no extra axioms). The single
   eigenvector is the equal-weight state `((up, N) + (down, P))/√2`.

## What is and is not observable (record 96 of `PREDICTIONS.md`; `scripts/ep_observables.py`)

Expectations were written down before the computation.

* **Cross-sections do not see it [numerical].** The singular values of the block are `2.288` and
  `0.874` (distinct). The Klein–Nishina linear-polarisation asymmetry at 511 keV peaks at `81.7°`
  (`0.692`); at `90°` it is `2/3` and the cross-section has non-zero slope. Nothing marks the point.
* **It is a statement about relative phases [numerical].** The discriminant vanishes only in the
  co-rotating frame: turning the spin frame by `0°, 30°, 60°, 120°` gives `|disc| = 8.26, 6.40,
  4.27, 0`. The rotation is a relative phase between the two states of the block, so the degeneracy
  could only show up in interference of `(up, N)` with `(down, P)`, i.e. in correlations of the
  transverse electron spin with photon linear polarisation at `45°`. Those correlations were not
  computed here.
* **Repetition [numerical].** For `n` identical steps, `(A/λ₀)ⁿ = 1 + nN` grows linearly at the
  point and exponentially nearby (`u = 100°`: `0.37, 2.4, 11, 271` at `n = 1, 5, 10, 20`). No
  physical process repeating the same step on one electron–photon pair is known to us.

So the point is an exact property of the amplitude in a natural frame, **not** a single-scattering
effect and not a basis for a sensor.

## Remark after the computation (not a prediction)

The ratio of the two singular values at the 511 keV point is `(√5 + 1)/(√5 − 1) = φ² = 2.618…`
(`φ` the golden ratio), because the integer matrix `[[3, −1], [1, 1]]` has singular values
`√5 ± 1`. It was noticed after the computation; no meaning is claimed.

## Related work [literature]

Exceptional points and the square-root splitting near them are standard (W. D. Heiss,
arXiv:1210.7536; review arXiv:2609.01239). Defective Jones matrices are known in polarisation
optics. Two broad searches found no description of an exceptional point in the Compton amplitude;
that is not evidence that none exists. The 511 keV / near-90° configuration is used in Compton
polarimetry of annihilation photons (e.g. arXiv:2611.09738, arXiv:2604.25034).

## Reproduce

```
lake build FHQM.ComptonExact                 # Lean statements
python3 scripts/compton_ring_symbolic.py     # exact closed forms (sympy), item 2.x
python3 scripts/ep_observables.py            # record 96 (numpy)
```
