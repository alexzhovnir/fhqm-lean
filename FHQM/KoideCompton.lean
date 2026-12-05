/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.KoideRule

/-!
# The triangle and the square as one Compton event

A photon of energy `ε` (units `m = c = 1`) is scattered by an electron at rest through the angle
with cosine `c` and sine `s`; `ε'` is its energy afterwards. The electron then has the energy
`γ = 1 + ε − ε'` and the momentum `(ε − ε' c, −ε' s)`.

* `compton_formula`: the mass-shell condition of the recoiling electron is Compton's formula
  `ε' (1 + ε(1 − c)) = ε`.
* `compton_circle`: for every scattering angle `(1 + ε) γ − ε p∥ = 1 + ε`. In velocity space (the
  hyperbolic plane) the recoil velocities therefore lie on a circle about the centre-of-mass
  velocity `ε/(1 + ε)`, and the circle passes through the rest point.
* `compton_unit_photon`: for `ε = 1` (a photon with the electron's rest energy). Scattered straight
  back, the photon keeps `1/3`, the electron has `γ = 5/3` and momentum `4/3` (so `e^η = 3`, the
  rapidity `ln 3`). Scattered through a right angle, the energy is shared equally and `γ = 3/2`.
  The analysing power at a right angle is `2/3`.
* `half_speed_aberration`: the boost to the centre of mass (`β = 1/2`) sends the directions with
  cosines `0`, `1/2`, `−1` (right angle, `60°`, straight back) to the cosines `−1/2`, `0`, `−1`
  (`120°`, `90°`, straight back): the photon rays of the right-angle scatterings are the vertices
  of an ideal triangle about the centre of mass, those of the `60°` and backward scatterings — of
  an ideal square.
* `right_angle_third_turn`: `2x² − 1 = −x` with `x > 0` only for `x = 1/2`. Here `x = cos(π/n)` is
  the speed of the centre of mass for which the recoil circle is the inscribed circle of the ideal
  `n`-gon, `2x² − 1 = cos(2π/n)` is a step of `1/n` turn there, and `−x` is the image of a right
  angle of the rest frame. So a right angle is a step of `1/n` turn only for `n = 3`, and then
  `ε = x/(1 − x) = 1`.
* `silver_balance`, `silver_root`, `silver_recoil`: an electron with `e^η = u` balances the
  momentum of a photon of unit energy (`sinh η = 1`) iff `u² − 2u − 1 = 0`, i.e. `u = 1 + √2`; the
  photon then has the energy `u` in the electron's frame and the recoil circle has
  `tanh = u/(1 + u) = √2/2`: Koide's circle.

Numerics: `scripts/koide_bridges.py`, section AL. None of this fixes the Brannen angle: sharing the
incoming photon, the triangle and the square give `δ = π/12`, a massless electron.

## The amplitude (sections BJ – BS of the script; `docs/AMPLITUDE_RING_EN.md`)

The later statements of this file (`act_*`, `half_wave_*`, `closed_ring_*`, `symbol_*`,
`odd_ring_*`, `hexagon_*`, `link_*`, `simplex_*`, `tetra_*`, `pauli_*`, `tangency_*`,
`tangent_line_koide`, `spin_rotation_koide`, `electric_magnetic_split`, `ring_levels_sums`,
`koide_balance`, `ideal_centres_koide`, `schannel_*`, `helicity_half_wave`, `one_channel_*`,
`bloch_koide_curve`, `osculating_axis_defect`, `exceptional_point_char`, `pauli_exceptional_element`,
`ring_centres_any_energy`)
concern the tree-level Compton amplitude restricted to a few photon directions. **They are
arithmetic or algebra on closed forms that were obtained numerically (several of them fitted;
those of the planar ring were later checked exactly by computer algebra,
`scripts/compton_ring_symbolic.py`); no Dirac matrix and no amplitude is formalised here.**
What each one certifies is listed in section 8 of `docs/AMPLITUDE_RING_EN.md`. In particular the
"zero" of the ring of three is the mean of two levels, not an eigenvalue.
-/

namespace FHQM

/-- Compton's formula is the mass-shell condition of the recoiling electron. -/
theorem compton_formula (ε ε' c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    (1 + ε - ε') ^ 2 - ((ε - ε' * c) ^ 2 + (ε' * s) ^ 2) = 1 ↔ ε' * (1 + ε * (1 - c)) = ε := by
  constructor
  · intro h
    linear_combination (-1 / 2 : ℝ) * h - ε' ^ 2 / 2 * hcs
  · intro h
    linear_combination (-2 : ℝ) * h - ε' ^ 2 * hcs

/-- The recoil velocities lie on a circle about the centre-of-mass velocity: the product of the
electron's velocity with the total momentum `(1 + ε, ε, 0)` does not depend on the angle. -/
theorem compton_circle (ε ε' c : ℝ) (h : ε' * (1 + ε * (1 - c)) = ε) :
    (1 + ε) * (1 + ε - ε') - ε * (ε - ε' * c) = 1 + ε := by
  linear_combination (-1 : ℝ) * h

/-- The numbers of the event for a photon with the electron's rest energy. -/
theorem compton_unit_photon :
    (1 : ℝ) / (1 + 1 * (1 - (-1))) = 1 / 3 ∧ (1 + 1 - 1 / 3 : ℝ) = 5 / 3
      ∧ (5 / 3 : ℝ) ^ 2 - (4 / 3) ^ 2 = 1 ∧ (5 / 3 : ℝ) + 4 / 3 = 3
      ∧ (1 : ℝ) / (1 + 1 * (1 - 0)) = 1 / 2 ∧ (3 / 2 : ℝ) ^ 2 - (1 ^ 2 + (1 / 2) ^ 2) = 1
      ∧ (1 : ℝ) / (1 / 2 + 2 - 1) = 2 / 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- The boost with speed `1/2` sends a right angle to `120°`, `60°` to a right angle and the
backward direction to itself. -/
theorem half_speed_aberration :
    ((0 : ℝ) - 1 / 2) / (1 - 1 / 2 * 0) = -1 / 2 ∧ ((1 / 2 : ℝ) - 1 / 2) / (1 - 1 / 2 * (1 / 2)) = 0
      ∧ ((-1 : ℝ) - 1 / 2) / (1 - 1 / 2 * (-1)) = -1 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- A right angle of the rest frame is a step of `1/n` turn about the centre of mass only for
`cos(π/n) = 1/2`, i.e. `n = 3`. -/
theorem right_angle_third_turn (x : ℝ) (hx : 0 < x) : 2 * x ^ 2 - 1 = -x ↔ x = 1 / 2 := by
  constructor
  · intro h
    have h1 : (2 * x - 1) * (x + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h1 with h2 | h2
    · linarith
    · linarith
  · intro h
    rw [h]
    norm_num

/-- Momentum balance with a photon of unit energy: `sinh η = 1` for `u = e^η`. -/
theorem silver_balance (u : ℝ) (hu : u ≠ 0) : (u - u⁻¹) / 2 = 1 ↔ u ^ 2 - 2 * u - 1 = 0 := by
  have h1 : u * u⁻¹ = 1 := mul_inv_cancel₀ hu
  constructor
  · intro h
    linear_combination (2 * u) * h + h1
  · intro h
    linear_combination (u⁻¹ / 2) * h - (u / 2 - 1) * h1

/-- The positive root is the silver ratio `1 + √2 = e^C`, `C` the radius of Koide's circle. -/
theorem silver_root : (1 + √2) ^ 2 - 2 * (1 + √2) - 1 = 0 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination h2

/-- For the photon energy `1 + √2` the centre of mass moves with the speed `√2/2`: the recoil
circle is Koide's circle. -/
theorem silver_recoil : (1 + √2) / (1 + (1 + √2)) = √2 / 2 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < 1 + (1 + √2) := by positivity
  rw [div_eq_iff hpos.ne']
  linear_combination (-1 / 2 : ℝ) * h2

/-- The act repeated on the created light closes after three steps: a path with steps `d = 2 ln φ`
(`cosh (d/2) = √5/2`) and turns `τ` with `cos (τ/2) = 1/√5` has `cosh (d/2) · cos (τ/2) = 1/2 =
cos (π/3)`, the condition for a regular triangle (section AM). -/
theorem creation_closes : √5 / 2 * (√5)⁻¹ = 1 / 2 := by
  have h : (√5 : ℝ) * (√5)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))
  linear_combination (1 / 2 : ℝ) * h

/-- The act repeated against the created light runs along a horocycle: with `cos (τ/2) = 2/√5`
the same product equals `1`. -/
theorem creation_horocycle : √5 / 2 * (2 * (√5)⁻¹) = 1 := by
  have h : (√5 : ℝ) * (√5)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))
  linear_combination h

/-- Mass as a product of a "left" and a "right" share: for a point `(c, s)` of the unit circle
`2(1 − c)(1 − s) = (1 − c − s)²`. With `c = cos A`, `s = sin A` the right-hand side is the square of
the root `1 − √2 cos(A − π/4)`, and the two factors on the left are the products of the vertex ray
with the two rays of the lepton line, which stand at a right angle (section AP). -/
theorem left_right_product (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    2 * (1 - c) * (1 - s) = (1 - c - s) ^ 2 := by
  linear_combination (-1 : ℝ) * h

/-- The chiral shares of a moving electron of definite helicity are `1/(1 + u²)` and
`u²/(1 + u²)`, `u = e^η`. On the recoil circle (`u² = 3`) they are `1/4` and `3/4`; after
back-scattering (`u = 3`, speed `4/5`) they are `1/10` and `9/10` (section AW). -/
theorem chirality_shares :
    (1 : ℝ) / (1 + 3) = 1 / 4 ∧ (3 : ℝ) / (1 + 3) = 3 / 4
      ∧ (1 : ℝ) / (1 + 3 ^ 2) = 1 / 10 ∧ (3 : ℝ) ^ 2 / (1 + 3 ^ 2) = 9 / 10 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Threshold gain `1 / cos (pi/n)` of a ring of `n` identical lagging stages: it is `2` for three
stages and `√2` for four (section BE). -/
theorem ring_threshold :
    1 / Real.cos (Real.pi / 3) = 2 ∧ 1 / Real.cos (Real.pi / 4) = √2 := by
  constructor
  · rw [Real.cos_pi_div_three]; norm_num
  · rw [Real.cos_pi_div_four, one_div, inv_div, div_eq_iff (by positivity)]
    exact (Real.mul_self_sqrt (by norm_num)).symm

/-- The cusp of unit area above the horocycle through the points of contact is cut by the echo
levels (each back-scattering reddens the light threefold) into strips `2/3, 2/9, 2/27, …`; they
add up to one radian (section BI). -/
theorem echo_strips : ∑' n : ℕ, (2 / 3 : ℝ) * (1 / 3) ^ n = 1 := by
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- The echo factor `(1 + c)/(1 - c)`, `c = cos (pi/n)`, is `3` for three vertices (section BI). -/
theorem echo_factor_three :
    (1 + Real.cos (Real.pi / 3)) / (1 - Real.cos (Real.pi / 3)) = 3 := by
  rw [Real.cos_pi_div_three]; norm_num

/-- Mandelstam variables of Compton scattering in units of the electron mass, `s = 1 + 2ε`,
`t = -2εε'(1 - c)`, `u = 1 - 2ε'`, add up to `2` by Compton's formula (section BJ). -/
theorem act_mandelstam (ε ε' c : ℝ) (h : ε' * (1 + ε * (1 - c)) = ε) :
    (1 + 2 * ε) + (-2 * ε * ε' * (1 - c)) + (1 - 2 * ε') = 2 := by
  linear_combination (-2 : ℝ) * h

/-- At the special point (`ε = 1`, a right angle, `ε' = 1/2`) they are `3`, `-1` and `0`: the
virtual electron of the crossed diagram is on the light cone (section BJ). -/
theorem act_special_point :
    (1 : ℝ) + 2 * 1 = 3 ∧ -2 * (1 : ℝ) * (1 / 2) * (1 - 0) = -1 ∧ (1 : ℝ) - 2 * (1 / 2) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- The link operator of the act is `(1 + i)/2` times the integer matrix `[[3, -1], [1, 1]]`,
whose characteristic polynomial is `(x - 2)²`: a single eigenvalue, `1 + i` (section BJ). -/
theorem act_link_double_root (x : ℝ) : (3 - x) * (1 - x) - (-1) * 1 = (x - 2) ^ 2 := by ring

/-- The phase of the link in the turning basis: `tan φ = tan (θ_cm/2) / √s` with `θ_cm` a third of
a turn and `s = 3`, so `φ` is half a right angle (section BJ). -/
theorem act_spin_phase : Real.tan (Real.pi / 3) / √3 = Real.tan (Real.pi / 4) := by
  have h3 : (√3 : ℝ) ≠ 0 := by positivity
  rw [Real.tan_pi_div_four, Real.tan_eq_sin_div_cos, Real.sin_pi_div_three, Real.cos_pi_div_three]
  field_simp

/-- The ring of three built from the amplitudes alone: on-site term `2` (the forward amplitude),
trace of the link operator `2 (1 + i)`; at the Bloch phase `π` the centre of the doublet is
`2 + 2 √2 cos (π - π/4) = 0`: an exact zero level (section BK). -/
theorem act_zero_level : 2 + 2 * √2 * Real.cos (Real.pi - Real.pi / 4) = 0 := by
  have h : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [Real.cos_pi_sub, Real.cos_pi_div_four]
  linear_combination (-1 : ℝ) * h

/-- On the family where the recoil circle is inscribed in the ideal polygon the link operator has
the single eigenvalue `(1 + c) + i (1 - c)`, `c` the cosine of the angle in the rest frame; its
squared modulus is `2 (1 + c²)` (section BK). -/
theorem link_modulus (c : ℝ) : (1 + c) ^ 2 + (1 - c) ^ 2 = 2 * (1 + c ^ 2) := by ring

/-- For a right angle (`c = 0`) the squared modulus is `2` and the Koide number of the three
centres, `(1 + r²/2)/3`, is `2/3` (section BK). -/
theorem koide_from_right_angle : (1 + 2 * (1 + (0 : ℝ) ^ 2) / 2) / 3 = 2 / 3 := by norm_num

/-- The symbol of the ring (half the trace of the link operator in the turning basis) has the real
part `cos (u/2) ((3s - 1) + (s + 1) cos u) / ((s + 1) + (s - 1) cos u)`.  At `s = 3` the two
brackets are proportional for every angle, so the real part is `2 cos (u/2)`: a single harmonic
of the in-plane angle (section BL).  This is a property of this trace (equal weights of both
polarisations), not a partial wave. -/
theorem half_wave_point (c : ℝ) : (3 * 3 - 1) + (3 + 1) * c = 2 * ((3 + 1) + (3 - 1) * c) := by ring

/-- The two brackets are proportional only at `s = 3` (`s = 0` is not a physical energy).  For
other polarisation combinations the same test gives other energies (section BQ), and the
condition is the same as the vanishing of the centre in `closed_ring_zero_level`. -/
theorem half_wave_unique (s : ℝ) (h : (3 * s - 1) * (s - 1) = (s + 1) ^ 2) : s = 0 ∨ s = 3 := by
  have h2 : s * (s - 3) = 0 := by linear_combination h / 2
  rcases mul_eq_zero.mp h2 with h0 | h3
  · exact Or.inl h0
  · exact Or.inr (by linarith)

/-- The closed ring of three directions: the real part of the symbol at `120°` is
`(5s - 3)/(2(s + 3))`, and the vanishing centre (a mean of two levels, not a level) needs it to be
`1`: exactly `s = 3` (section BL). -/
theorem closed_ring_zero_level (s : ℝ) (hs : s + 3 ≠ 0) :
    (5 * s - 3) / (2 * (s + 3)) = 1 ↔ s = 3 := by
  constructor
  · intro h
    have h2 : (2 * (s + 3) : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hs
    rw [div_eq_one_iff_eq h2] at h
    linarith
  · intro h
    subst h
    norm_num

/-- Koide's relation on the closed ring of three, `|t|² = 2`, is the cubic
`s (5s - 3)² + 27 (s + 1)² = 8 s (s + 3)²`, which factors as `(s - 3)(17 s² - 9)`: above the
threshold `s = 1` the only root is `s = 3` (section BL). -/
theorem closed_ring_koide_factor (s : ℝ) :
    s * (5 * s - 3) ^ 2 + 27 * (s + 1) ^ 2 - 8 * s * (s + 3) ^ 2 = (s - 3) * (17 * s ^ 2 - 9) := by
  ring

/-- The closed form of the symbol at the special point (`s = 3`, `cos u = -1/2`, `cos (u/2) = 1/2`,
`sin (u/2) = √3/2`): real part `1`, imaginary part `1` (section BL). -/
theorem symbol_special_point :
    (1 / 2 : ℝ) * ((3 * 3 - 1) + (3 + 1) * (-1 / 2)) / ((3 + 1) + (3 - 1) * (-1 / 2)) = 1 ∧
      2 * (3 + 1) * (√3 / 2) ^ 3 / (√3 * ((3 + 1) + (3 - 1) * (-1 / 2))) = 1 := by
  have hh : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  constructor
  · norm_num
  · have hd : (√3 * ((3 + 1) + (3 - 1) * (-1 / 2)) : ℝ) ≠ 0 := by
      have : ((3 + 1) + (3 - 1) * (-1 / 2) : ℝ) = 3 := by norm_num
      rw [this]
      positivity
    rw [div_eq_one_iff_eq hd]
    linear_combination √3 * hh

/-- With `Re t = 2 cos (u/2)` the level of a ring of three directions at the Bloch phase `π` is
`2 + 4 (-cos (π/3)) = 0` (section BL). -/
theorem odd_ring_zero_three : 2 + 4 * (-Real.cos (Real.pi / 3)) = 0 := by
  rw [Real.cos_pi_div_three]
  norm_num

/-- The same for five directions with links between all pairs:
`2 + 4 (-cos (π/5) + cos (2π/5)) = 0` (section BL). -/
theorem odd_ring_zero_five :
    2 + 4 * (-Real.cos (Real.pi / 5) + Real.cos (2 * (Real.pi / 5))) = 0 := by
  have h : 4 * Real.cos (Real.pi / 5) ^ 2 - 2 * Real.cos (Real.pi / 5) - 1 = 0 :=
    Real.quadratic_root_cos_pi_div_five
  rw [Real.cos_two_mul]
  linear_combination 2 * h

/-- The hexagon of two triangles at `s = 3`: on-site `2`, links `t(60°) = √3 + i √3/15`,
`t(120°) = 1 + i`, `t(180°) = 4 i √3/3`; the centre at the Bloch phase `30°` is `6 + (12/5) √3`
(section BL). -/
theorem hexagon_top_level :
    2 + (2 * √3 * (√3 / 2) + 2 * √3 / 15 * (1 / 2)) + (2 * (1 / 2) + 2 * (√3 / 2)) + 4 * √3 / 3
      = 6 + 12 / 5 * √3 := by
  have h : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  linear_combination h

/-- The discriminant of the link operator is `(4/w) ((w - 1)² - sin² θ) e^{-iθ}`; its real factor
vanishes exactly on `w - 1 = ± sin θ`: the recoil circle inscribed in the ideal polygon
(section BL). -/
theorem link_discriminant_factor (w sn : ℝ) :
    (w - 1) ^ 2 - sn ^ 2 = (w - 1 - sn) * (w - 1 + sn) := by ring

/-- The triangle (rest, centre of mass, scattered photon) in velocity space has the angles `π/2`,
`π/3`, `0` at the special point: its area is `π/6`, one of the six pieces cut from the ideal
triangle by its medians, and the ideal angle `π/12` is half of it (section BL). -/
theorem act_piece_area :
    Real.pi - (Real.pi / 2 + Real.pi / 3) = Real.pi / 6 ∧ Real.pi / 6 / 2 = Real.pi / 12 := by
  constructor <;> ring

/-- `N` equal light-like vectors pointing to the vertices of a regular simplex, the electron being
the sum of `N - 1` of them: `s = N/(N - 2)` and `cos u = c = -1/(N - 1)`, so
`tan² (u/2) = (1 - c)/(1 + c) = s` and the angle in the rest frame is a right angle for every `N`
(section BM).  In three space dimensions this allows the triangle and the tetrahedron only. -/
theorem simplex_right_angle (N c : ℝ) (hc : c * (N - 1) = -1) :
    (N - 2) * (1 - c) = N * (1 + c) := by
  linear_combination (-2 : ℝ) * hc

/-- The ring on the regular tetrahedron at `s = 2`: the four-fold levels `-4(s - 1)/(s + 2) = -1`
and `4(s + 3)/(s + 2) = 5`, and the centre `8s/(s + 2) = 4` of the two two-fold levels
(section BM). -/
theorem tetra_special_levels :
    -4 * ((2 : ℝ) - 1) / (2 + 2) = -1 ∧ 4 * ((2 : ℝ) + 3) / (2 + 2) = 5 ∧
      8 / ((2 : ℝ) + 2) * 2 = 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- The closed forms of the sixteen levels add up to the trace `32` at every energy (`d` stands
for `1/√s`) (section BM). -/
theorem tetra_levels_trace (s d : ℝ) (hs : s + 2 ≠ 0) :
    2 * (8 / (s + 2) * (s - d) + 8 / (s + 2) * (s + d))
      + 4 * (-4 * (s - 1) / (s + 2) + 0 + 4 * (s + 3) / (s + 2)) = 32 := by
  field_simp
  ring

/-- At `s = 2` the squares of the sixteen levels `4 ± √2` (twice each), `-1`, `0`, `5` (four times
each) add up to `176`, the value fixed by the Klein–Nishina formula (section BM). -/
theorem tetra_levels_square_sum :
    2 * ((4 - √2) ^ 2 + (4 + √2) ^ 2) + 4 * ((-1 : ℝ) ^ 2 + 0 ^ 2 + 5 ^ 2) = 176 := by
  have h : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  linear_combination 4 * h

/-- The moduli of the four-fold levels are proportional to `s - 1`, `0`, `s + 3`.  Koide's
relation `3 Σ x² = 2 (Σ x)²` for them is `(s + 1)² = 12` (section BM). -/
theorem tetra_koide_moduli (s : ℝ) :
    3 * ((s - 1) ^ 2 + 0 ^ 2 + (s + 3) ^ 2) - 2 * ((s - 1) + 0 + (s + 3)) ^ 2
      = -2 * ((s + 1) ^ 2 - 12) := by ring

/-- It holds at `s = 2 √3 - 1`, which is not the tetrahedral point `s = 2` (section BM). -/
theorem tetra_koide_point : (2 * √3 - 1 + 1) ^ 2 = 12 := by
  have h : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  linear_combination 4 * h

/-- With an anomalous magnetic moment `κ` (so `g/2 = 1 + κ`) the centre of the doublet of the ring
of three that vanishes for the Dirac electron — the half-trace of a `2 × 2` block, not a level —
equals `(1 - (1 + κ)²)/2`; it vanishes exactly at `g = 2` or `g = -2` (section BN; see
`pauli_block_det` for the two levels themselves). -/
theorem pauli_zero_level (κ : ℝ) : (1 - (1 + κ) ^ 2) / 2 = 0 ↔ κ = 0 ∨ κ = -2 := by
  constructor
  · intro h
    have h2 : κ * (κ + 2) = 0 := by linear_combination (-2 : ℝ) * h
    rcases mul_eq_zero.mp h2 with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  · rintro (h | h) <;> subst h <;> norm_num

/-- The symbol becomes `(1 + i)(1 + i e/2)`, `e` being that level: real part `1 - e/2`, imaginary
part `1 + e/2`.  It moves along the tangent to the circle `|t|² = 2`: the squared modulus changes
only at second order (section BN). -/
theorem pauli_tangent (e : ℝ) : (1 - e / 2) ^ 2 + (1 + e / 2) ^ 2 = 2 + e ^ 2 / 2 := by ring

/-- Hence the Koide number of the three centres, `(1 + |t|²/2)/3`, is `2/3 + e²/12`: unchanged at
first order (section BN). -/
theorem pauli_koide_shift (e : ℝ) : (1 + (2 + e ^ 2 / 2) / 2) / 3 = 2 / 3 + e ^ 2 / 12 := by ring

/-- Tangency of a deformation of the ideal means `E = 3 + √3, 0, 3 - √3`: the Koide number is
unchanged at first order iff `Σ (E_k - 4) δE_k = 0`.  The shift produced by the Pauli term,
`δE = (e (√3 - 1)/2, e, -e (√3 + 1)/2)`, satisfies it (section BO). -/
theorem tangency_pauli (e : ℝ) :
    ((3 + √3) - 4) * (e * (√3 - 1) / 2) + (0 - 4) * e
      + ((3 - √3) - 4) * (-(e * (√3 + 1) / 2)) = 0 := by
  have h : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  linear_combination e * h

/-- So does the echo `H + ε H²`, whose shift of the means is `E² + 2` (the `2` is the square of
the half-splitting `√2`) (section BO). -/
theorem tangency_echo :
    ((3 + √3) - 4) * ((3 + √3) ^ 2 + 2) + (0 - 4) * ((0 : ℝ) ^ 2 + 2)
      + ((3 - √3) - 4) * ((3 - √3) ^ 2 + 2) = 0 := by
  have h : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  linear_combination 10 * h

/-- The cube `H + ε H³` (shift `E³ + 6E`) does not: the functional equals `72` (section BO). -/
theorem tangency_cube_fails :
    ((3 + √3) - 4) * ((3 + √3) ^ 3 + 6 * (3 + √3)) + (0 - 4) * ((0 : ℝ) ^ 3 + 6 * 0)
      + ((3 - √3) - 4) * ((3 - √3) ^ 3 + 6 * (3 - √3)) = 72 := by
  have h : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  linear_combination (2 * √3 ^ 2 + 54) * h

/-- Any motion along the tangent, `t = (1 + i)(1 + i τ)`, has `|t|² = 2 + 2τ²`, hence the Koide
number `2/3 + τ²/3`: second order, the same for every tangent deformation (section BO). -/
theorem tangent_line_koide (τ : ℝ) :
    (1 + ((1 - τ) ^ 2 + (1 + τ) ^ 2) / 2) / 3 = 2 / 3 + τ ^ 2 / 3 := by ring

/-- A spin rotation by `2χ` on each link gives `t = (1 + i)(cos χ + (i/2) sin χ)`, hence the Koide
number `2/3 - sin² χ/4` (section BO). -/
theorem spin_rotation_koide (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    (1 + 2 * (c ^ 2 + s ^ 2 / 4) / 2) / 3 = 2 / 3 - s ^ 2 / 4 := by
  linear_combination (1 / 3 : ℝ) * h

/-- The symbol at the special point splits into an electric part `(3 + 5i)/4` and `(g/2)²` times a
magnetic part `(1 - i)/4`; with `μ = g/2` this is `(1 + i)(1 + i e/2)`, `e = (1 - μ²)/2`
(real and imaginary parts) (section BO). -/
theorem electric_magnetic_split (μ : ℝ) :
    3 / 4 + μ ^ 2 / 4 = 1 - ((1 - μ ^ 2) / 2) / 2 ∧
      5 / 4 - μ ^ 2 / 4 = 1 + ((1 - μ ^ 2) / 2) / 2 := by
  constructor <;> ring

/-- A ring of three with on-site term `a` and link symbol `t = x + i y` has the levels
`a + x + √3 y`, `a - 2x`, `a + x - √3 y` (Bloch phases `π/3`, `π`, `5π/3`): their sum is `3a`
and the sum of their squares is `3a² + 6 |t|²` (section BP). -/
theorem ring_levels_sums (a x y : ℝ) :
    (a + (x + √3 * y)) + (a - 2 * x) + (a + (x - √3 * y)) = 3 * a ∧
      (a + (x + √3 * y)) ^ 2 + (a - 2 * x) ^ 2 + (a + (x - √3 * y)) ^ 2
        = 3 * a ^ 2 + 6 * (x ^ 2 + y ^ 2) := by
  have h : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  constructor
  · ring
  · linear_combination (2 * y ^ 2) * h

/-- Hence the Koide number of such a ring is `(1 + 2 |t|²/a²)/3`, and it equals `2/3` exactly
when `a² = 2 |t|²`: Koide's relation is the balance between staying on a site and hopping to the
two neighbours (section BP; `T` stands for `|t|²`). -/
theorem koide_balance (a T : ℝ) (ha : a ≠ 0) :
    (1 + 2 * T / a ^ 2) / 3 = 2 / 3 ↔ a ^ 2 = 2 * T := by
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  constructor
  · intro h
    have h1 : 2 * T / a ^ 2 = 1 := by linarith
    have h2 := (div_eq_one_iff_eq ha2).mp h1
    linarith
  · intro h
    rw [← h, div_self ha2]
    norm_num

/-- The three centres of the ring of three at the special point, `3 + √3`, `0`, `3 - √3`, have
the Koide number `Σ E² / (Σ E)² = 2/3` (sections BK, BQ). -/
theorem ideal_centres_koide :
    ((3 + √3) ^ 2 + (0 : ℝ) ^ 2 + (3 - √3) ^ 2) / ((3 + √3) + 0 + (3 - √3)) ^ 2 = 2 / 3 := by
  have h : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hn : (3 + √3) ^ 2 + (0 : ℝ) ^ 2 + (3 - √3) ^ 2 = 24 := by linear_combination 2 * h
  have hd : ((3 + √3) + 0 + (3 - √3)) ^ 2 = (36 : ℝ) := by ring
  rw [hn, hd]
  norm_num

/-- The direct (electron-pole) diagram restricted to `N` balanced directions has the levels `0`,
`N (1 - a)`, `N (1 + a)` with `a = m/√s`; their Koide number is `(1 + a²)/2` for every `N`
(section BQ). -/
theorem schannel_levels_koide (N a : ℝ) (hN : N ≠ 0) :
    ((N * (1 - a)) ^ 2 + 0 ^ 2 + (N * (1 + a)) ^ 2) / (N * (1 - a) + 0 + N * (1 + a)) ^ 2
      = (1 + a ^ 2) / 2 := by
  have hs : N * (1 - a) + 0 + N * (1 + a) = 2 * N := by ring
  rw [hs]
  field_simp
  ring

/-- It equals `2/3` exactly when `a² = m²/s = 1/3` (section BQ). -/
theorem schannel_koide_point (a : ℝ) : (1 + a ^ 2) / 2 = 2 / 3 ↔ a ^ 2 = 1 / 3 := by
  constructor <;> intro h <;> linarith

/-- In the symmetry type whose centre vanishes at `g = 2`, the two levels are
`e ± ½ √(G² + 6G + 1)` with `G = (g/2)²` and `e = (1 - G)/2`; their product is `-2G`: it vanishes
only at `g = 0`, so the ring of three has no zero level at `g = 2` (section BQ). -/
theorem pauli_block_det (G : ℝ) :
    ((1 - G) / 2) ^ 2 - (G ^ 2 + 6 * G + 1) / 4 = -2 * G := by ring


/-- The Hermitian part of the link operator of the ring is `2 cos (u/2)` plus a common factor
times an angle-independent matrix `K(s) = [[s - 1, -i (s - 1)], [i (s - 1), s - 5]]` (section BR).
Its half-trace is `s - 3` and its determinant is `-4 (s - 1)`: negative for every `s > 1`, so `K`
is indefinite and "the real part is a single harmonic" is one linear condition on the polarisation
state. -/
theorem link_hermitian_part (s : ℝ) :
    ((s - 1) + (s - 5)) / 2 = s - 3 ∧ (s - 1) * (s - 5) - (s - 1) * (s - 1) = -4 * (s - 1) := by
  constructor <;> ring

/-- For one state of total helicity `1/2` the amplitude is
`2 cos (u/2) ((2s - 1) + cos u)/((s + 1) + (s - 1) cos u)`; the two brackets coincide for every
angle exactly at `s = 2` (section BR). -/
theorem helicity_half_wave (s : ℝ) :
    (∀ c : ℝ, (2 * s - 1) + c = (s + 1) + (s - 1) * c) ↔ s = 2 := by
  constructor
  · intro h
    have h0 := h 0
    norm_num at h0
    linarith
  · rintro rfl c
    ring

/-- On the closed ring of three the derivative of Koide's number with respect to the anomalous
moment at `κ = 0` is `(s - 1)(s - 3)/(2 (s + 3)²)` (section BR): above the threshold it vanishes
only at `s = 3`, where `120°` is a right angle in the rest frame. -/
theorem pauli_tangent_slope (s : ℝ) (hs : 1 < s) :
    (s - 1) * (s - 3) / (2 * (s + 3) ^ 2) = 0 ↔ s = 3 := by
  have h : s + 3 ≠ 0 := ne_of_gt (by linarith)
  have h3 : (2 * (s + 3) ^ 2 : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 h)
  rw [div_eq_zero_iff]
  constructor
  · rintro (h1 | h1)
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · linarith
      · linarith
    · exact absurd h1 h3
  · rintro rfl
    left
    norm_num

/-- A ring with one internal state per direction (spin along the normal, circularly polarised
photon) has at `s = 3` the levels `0`, `3 - √3/2`, `3 + √3/2` (section BR): a true zero level, but
Koide's number `13/24`, not `2/3`. -/
theorem one_channel_circular_koide :
    ((0 : ℝ) ^ 2 + (3 - √3 / 2) ^ 2 + (3 + √3 / 2) ^ 2) / (0 + (3 - √3 / 2) + (3 + √3 / 2)) ^ 2
      = 13 / 24 := by
  have h : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hn : (0 : ℝ) ^ 2 + (3 - √3 / 2) ^ 2 + (3 + √3 / 2) ^ 2 = 39 / 2 := by
    linear_combination (1 / 2 : ℝ) * h
  have hd : (0 + (3 - √3 / 2) + (3 + √3 / 2)) ^ 2 = (36 : ℝ) := by ring
  rw [hn, hd]
  norm_num


/-- A ring with one internal state per direction has the link `(1 + i)(1 + z)` with
`z = (n_z - i n_y)/2`, `n` the Bloch vector of the state (section BS).  Koide's relation,
`|1 + z|² = 1`, is the curve `n_z = -(n_y² + n_z²)/4` on the Bloch sphere. -/
theorem bloch_koide_curve (ny nz : ℝ) :
    (1 + nz / 2) ^ 2 + (ny / 2) ^ 2 = 1 ↔ nz = -(ny ^ 2 + nz ^ 2) / 4 := by
  constructor <;> intro h <;> nlinarith [h]

/-- A rigid rotation of the state about the axis `(1, 0, -2)/√5` of the Bloch sphere, by the angle
`ω` with `c = cos ω`, gives `n_y² = (4/5)(1 - c²)` and `n_z = -(2/5)(1 - c)`; the defect
`|1 + z|² - 1 = n_z + (n_y² + n_z²)/4` is then `-(4/25)(1 - c)²`: the contact with Koide's circle
is of second order, not exact (section BS; the axis is fitted). -/
theorem osculating_axis_defect (c : ℝ) :
    -(2 / 5) * (1 - c) + ((4 / 5) * (1 - c ^ 2) + (-(2 / 5) * (1 - c)) ^ 2) / 4
      = -(4 / 25) * (1 - c) ^ 2 := by ring

/-- The rule at an exceptional point (section BS).  In the basis of the eigenvector and its
orthogonal partner the link operator is `λ₀ (1 + N)` with `N = [[0, 1], [0, 0]]`; for a
perturbation `[[a, b], [c, d]]` the shifts `x` of the eigenvalue are the roots of
`x² - (a + d) x + (a d - c (λ₀ + b))`, so to leading order `x = ±√(λ₀ c)`: only the element `c`
between the eigenvector and its partner matters. -/
theorem exceptional_point_char (lam0 a b c d x : ℂ) :
    (a - x) * (d - x) - c * (lam0 + b) = x ^ 2 - (a + d) * x + (a * d - c * (lam0 + b)) := by
  ring

/-- For the Pauli term that element is `m = -(λ₀/2) ((2κ + κ²) + i κ²/2)`, i.e.
`m/λ₀ = -κ - κ²/2 - i κ²/4` (section BS): the eigenvalues of the link operator move by `±√κ`
relative to `λ₀`. -/
theorem pauli_exceptional_element (κ : ℝ) :
    -(1 / 2 : ℂ) * ((2 * (κ : ℂ) + (κ : ℂ) ^ 2) + Complex.I * (κ : ℂ) ^ 2 / 2)
      = -(κ : ℂ) - (κ : ℂ) ^ 2 / 2 - Complex.I * (κ : ℂ) ^ 2 / 4 := by ring

/-- The discriminant of the link operator at `120°` as a function of the energy: with
`w - 1 = 3 (s - 1)/(s + 3)` and `sin² θ = 12 s/(s + 3)²` the factor `(w - 1)² - sin² θ` is
`3 (3s - 1)(s - 3)/(s + 3)²` (section BS): it changes sign at `s = 3`. -/
theorem link_discriminant_energy (s : ℝ) (hs : s + 3 ≠ 0) :
    (3 * (s - 1) / (s + 3)) ^ 2 - 12 * s / (s + 3) ^ 2
      = 3 * (3 * s - 1) * (s - 3) / (s + 3) ^ 2 := by
  field_simp
  ring


/-- The centres of the full ring of three at any energy (section BR; `r = √s`): with
`Re t = (5s - 3)/(2(s + 3))` and `√3 Im t = 9(s + 1)/(2r(s + 3))` the outer centre
`2 + Re t + √3 Im t` is `[9(s + 1)/(2(s + 3))](1 + 1/r)` and the middle one, `2 - 2 Re t`, is
`-3(s - 3)/(s + 3)`.  The two non-zero centres are in the ratio `(r + 1)/(r - 1)` at every
energy; this form does not depend on the gauge, unlike the split into two diagrams. -/
theorem ring_centres_any_energy (s r : ℝ) (hs : s + 3 ≠ 0) (hr : r ≠ 0) :
    2 + (5 * s - 3) / (2 * (s + 3)) + 9 * (s + 1) / (2 * r * (s + 3))
        = 9 * (s + 1) / (2 * (s + 3)) * (1 + 1 / r) ∧
      2 - 2 * ((5 * s - 3) / (2 * (s + 3))) = -3 * (s - 3) / (s + 3) := by
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- The block of the symmetry type `3/2` of the ring of three at any energy and any anomalous
moment is `(3/(s + 3)) [[-(s - 1) h², i (s - 1) h], [-i (s - 1) h, 5 - s]]` with `h = g/2`
(section BR).  The determinant of the bracket is `-4 (s - 1) h²`: a level of this doublet vanishes
only at `g = 0`, and then at every energy. -/
theorem pauli_block_any_energy (s h : ℝ) :
    (-(s - 1) * h ^ 2) * (5 - s) - ((s - 1) * h) * ((s - 1) * h) = -4 * (s - 1) * h ^ 2 := by
  ring

/-- On the regular simplex of `N` light directions (space dimension `N - 1`) one level of the
restricted matrix is `(N - 4) · 2N (s - 1)/((N - 2) s + N)` (fitted to the numbers of section CC
for `N = 4 … 7`).  Above the threshold it vanishes exactly when `N = 4`: the zero level of the
tetrahedron is the factor `N - 4 = d - 3`. -/
theorem simplex_zero_level (N s : ℝ) (hN : 2 < N) (hs : 1 < s) :
    (N - 4) * (2 * N * (s - 1)) / ((N - 2) * s + N) = 0 ↔ N = 4 := by
  have hd : (N - 2) * s + N ≠ 0 := by nlinarith
  have hn : 2 * N * (s - 1) ≠ 0 := by
    have h1 : 0 < N := by linarith
    have h2 : 0 < s - 1 := by linarith
    positivity
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · rcases mul_eq_zero.mp h with h1 | h1
      · linarith
      · exact absurd h1 hn
    · exact absurd h hd
  · rintro rfl
    left
    norm_num

end FHQM
