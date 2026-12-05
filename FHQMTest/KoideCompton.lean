import FHQM.KoideCompton
open FHQM

/-! The triangle and the square as one Compton event: Compton's formula, the recoil circle, the
numbers for a photon with the electron's rest energy, "a right angle is a third of a turn" only for
three, the silver ratio.  Then the statements about the tree-level amplitude (sections BJ – BQ of
the script, BR and BS): arithmetic and algebra on closed forms obtained numerically; see section 8
of `docs/AMPLITUDE_RING_EN.md` for what each certifies. -/

example (ε ε' c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    (1 + ε - ε') ^ 2 - ((ε - ε' * c) ^ 2 + (ε' * s) ^ 2) = 1 ↔ ε' * (1 + ε * (1 - c)) = ε :=
  compton_formula ε ε' c s hcs

example (ε ε' c : ℝ) (h : ε' * (1 + ε * (1 - c)) = ε) :
    (1 + ε) * (1 + ε - ε') - ε * (ε - ε' * c) = 1 + ε := compton_circle ε ε' c h

example : (5 / 3 : ℝ) ^ 2 - (4 / 3) ^ 2 = 1 := compton_unit_photon.2.2.1

example : (1 : ℝ) / (1 / 2 + 2 - 1) = 2 / 3 := compton_unit_photon.2.2.2.2.2.2

example : ((0 : ℝ) - 1 / 2) / (1 - 1 / 2 * 0) = -1 / 2 := half_speed_aberration.1

example (x : ℝ) (hx : 0 < x) : 2 * x ^ 2 - 1 = -x ↔ x = 1 / 2 := right_angle_third_turn x hx

example (u : ℝ) (hu : u ≠ 0) : (u - u⁻¹) / 2 = 1 ↔ u ^ 2 - 2 * u - 1 = 0 := silver_balance u hu

example : (1 + √2) ^ 2 - 2 * (1 + √2) - 1 = 0 := silver_root

example : (1 + √2) / (1 + (1 + √2)) = √2 / 2 := silver_recoil

/-- info: 'FHQM.compton_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms compton_formula

/-- info: 'FHQM.right_angle_third_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms right_angle_third_turn

/-- info: 'FHQM.silver_recoil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms silver_recoil

example : √5 / 2 * (√5)⁻¹ = 1 / 2 := creation_closes

example : √5 / 2 * (2 * (√5)⁻¹) = 1 := creation_horocycle

example (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : 2 * (1 - c) * (1 - s) = (1 - c - s) ^ 2 :=
  left_right_product c s h

example : (3 : ℝ) ^ 2 / (1 + 3 ^ 2) = 9 / 10 := chirality_shares.2.2.2

example : 1 / Real.cos (Real.pi / 3) = 2 ∧ 1 / Real.cos (Real.pi / 4) = √2 := ring_threshold

example : ∑' n : ℕ, (2 / 3 : ℝ) * (1 / 3) ^ n = 1 := echo_strips

example : (1 + Real.cos (Real.pi / 3)) / (1 - Real.cos (Real.pi / 3)) = 3 := echo_factor_three

/-- info: 'FHQM.echo_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms echo_strips

example (ε ε' c : ℝ) (h : ε' * (1 + ε * (1 - c)) = ε) :
    (1 + 2 * ε) + (-2 * ε * ε' * (1 - c)) + (1 - 2 * ε') = 2 := act_mandelstam ε ε' c h

example : (1 : ℝ) - 2 * (1 / 2) = 0 := act_special_point.2.2

example (x : ℝ) : (3 - x) * (1 - x) - (-1) * 1 = (x - 2) ^ 2 := act_link_double_root x

example : Real.tan (Real.pi / 3) / √3 = Real.tan (Real.pi / 4) := act_spin_phase

/-- info: 'FHQM.act_spin_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms act_spin_phase

example : 2 + 2 * √2 * Real.cos (Real.pi - Real.pi / 4) = 0 := act_zero_level

example (c : ℝ) : (1 + c) ^ 2 + (1 - c) ^ 2 = 2 * (1 + c ^ 2) := link_modulus c

example : (1 + 2 * (1 + (0 : ℝ) ^ 2) / 2) / 3 = 2 / 3 := koide_from_right_angle

/-- info: 'FHQM.act_zero_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms act_zero_level

example (c : ℝ) : (3 * 3 - 1) + (3 + 1) * c = 2 * ((3 + 1) + (3 - 1) * c) := half_wave_point c

example (s : ℝ) (h : (3 * s - 1) * (s - 1) = (s + 1) ^ 2) : s = 0 ∨ s = 3 := half_wave_unique s h

example (s : ℝ) (hs : s + 3 ≠ 0) : (5 * s - 3) / (2 * (s + 3)) = 1 ↔ s = 3 :=
  closed_ring_zero_level s hs

example (s : ℝ) :
    s * (5 * s - 3) ^ 2 + 27 * (s + 1) ^ 2 - 8 * s * (s + 3) ^ 2 = (s - 3) * (17 * s ^ 2 - 9) :=
  closed_ring_koide_factor s

example :
    (1 / 2 : ℝ) * ((3 * 3 - 1) + (3 + 1) * (-1 / 2)) / ((3 + 1) + (3 - 1) * (-1 / 2)) = 1 ∧
      2 * (3 + 1) * (√3 / 2) ^ 3 / (√3 * ((3 + 1) + (3 - 1) * (-1 / 2))) = 1 :=
  symbol_special_point

example : 2 + 4 * (-Real.cos (Real.pi / 3)) = 0 := odd_ring_zero_three

example : 2 + 4 * (-Real.cos (Real.pi / 5) + Real.cos (2 * (Real.pi / 5))) = 0 := odd_ring_zero_five

example :
    2 + (2 * √3 * (√3 / 2) + 2 * √3 / 15 * (1 / 2)) + (2 * (1 / 2) + 2 * (√3 / 2)) + 4 * √3 / 3
      = 6 + 12 / 5 * √3 :=
  hexagon_top_level

example (w sn : ℝ) : (w - 1) ^ 2 - sn ^ 2 = (w - 1 - sn) * (w - 1 + sn) :=
  link_discriminant_factor w sn

example : Real.pi - (Real.pi / 2 + Real.pi / 3) = Real.pi / 6 ∧ Real.pi / 6 / 2 = Real.pi / 12 :=
  act_piece_area

/-- info: 'FHQM.half_wave_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms half_wave_unique

/-- info: 'FHQM.odd_ring_zero_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms odd_ring_zero_five

example (N c : ℝ) (hc : c * (N - 1) = -1) : (N - 2) * (1 - c) = N * (1 + c) :=
  simplex_right_angle N c hc

example :
    -4 * ((2 : ℝ) - 1) / (2 + 2) = -1 ∧ 4 * ((2 : ℝ) + 3) / (2 + 2) = 5 ∧
      8 / ((2 : ℝ) + 2) * 2 = 4 :=
  tetra_special_levels

example (s d : ℝ) (hs : s + 2 ≠ 0) :
    2 * (8 / (s + 2) * (s - d) + 8 / (s + 2) * (s + d))
      + 4 * (-4 * (s - 1) / (s + 2) + 0 + 4 * (s + 3) / (s + 2)) = 32 :=
  tetra_levels_trace s d hs

example : 2 * ((4 - √2) ^ 2 + (4 + √2) ^ 2) + 4 * ((-1 : ℝ) ^ 2 + 0 ^ 2 + 5 ^ 2) = 176 :=
  tetra_levels_square_sum

example (s : ℝ) :
    3 * ((s - 1) ^ 2 + 0 ^ 2 + (s + 3) ^ 2) - 2 * ((s - 1) + 0 + (s + 3)) ^ 2
      = -2 * ((s + 1) ^ 2 - 12) :=
  tetra_koide_moduli s

example : (2 * √3 - 1 + 1) ^ 2 = 12 := tetra_koide_point

/-- info: 'FHQM.tetra_levels_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tetra_levels_trace

example (κ : ℝ) : (1 - (1 + κ) ^ 2) / 2 = 0 ↔ κ = 0 ∨ κ = -2 := pauli_zero_level κ

example (e : ℝ) : (1 - e / 2) ^ 2 + (1 + e / 2) ^ 2 = 2 + e ^ 2 / 2 := pauli_tangent e

example (e : ℝ) : (1 + (2 + e ^ 2 / 2) / 2) / 3 = 2 / 3 + e ^ 2 / 12 := pauli_koide_shift e

/-- info: 'FHQM.pauli_zero_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pauli_zero_level

example (e : ℝ) :
    ((3 + √3) - 4) * (e * (√3 - 1) / 2) + (0 - 4) * e
      + ((3 - √3) - 4) * (-(e * (√3 + 1) / 2)) = 0 :=
  tangency_pauli e

example :
    ((3 + √3) - 4) * ((3 + √3) ^ 2 + 2) + (0 - 4) * ((0 : ℝ) ^ 2 + 2)
      + ((3 - √3) - 4) * ((3 - √3) ^ 2 + 2) = 0 :=
  tangency_echo

example :
    ((3 + √3) - 4) * ((3 + √3) ^ 3 + 6 * (3 + √3)) + (0 - 4) * ((0 : ℝ) ^ 3 + 6 * 0)
      + ((3 - √3) - 4) * ((3 - √3) ^ 3 + 6 * (3 - √3)) = 72 :=
  tangency_cube_fails

example (τ : ℝ) : (1 + ((1 - τ) ^ 2 + (1 + τ) ^ 2) / 2) / 3 = 2 / 3 + τ ^ 2 / 3 :=
  tangent_line_koide τ

example (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    (1 + 2 * (c ^ 2 + s ^ 2 / 4) / 2) / 3 = 2 / 3 - s ^ 2 / 4 :=
  spin_rotation_koide c s h

example (μ : ℝ) :
    3 / 4 + μ ^ 2 / 4 = 1 - ((1 - μ ^ 2) / 2) / 2 ∧
      5 / 4 - μ ^ 2 / 4 = 1 + ((1 - μ ^ 2) / 2) / 2 :=
  electric_magnetic_split μ

/-- info: 'FHQM.tangency_echo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tangency_echo

example (a x y : ℝ) :
    (a + (x + √3 * y)) + (a - 2 * x) + (a + (x - √3 * y)) = 3 * a ∧
      (a + (x + √3 * y)) ^ 2 + (a - 2 * x) ^ 2 + (a + (x - √3 * y)) ^ 2
        = 3 * a ^ 2 + 6 * (x ^ 2 + y ^ 2) :=
  ring_levels_sums a x y

example (a T : ℝ) (ha : a ≠ 0) : (1 + 2 * T / a ^ 2) / 3 = 2 / 3 ↔ a ^ 2 = 2 * T :=
  koide_balance a T ha

/-- info: 'FHQM.koide_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms koide_balance


example :
    ((3 + √3) ^ 2 + (0 : ℝ) ^ 2 + (3 - √3) ^ 2) / ((3 + √3) + 0 + (3 - √3)) ^ 2 = 2 / 3 :=
  ideal_centres_koide

example (N a : ℝ) (hN : N ≠ 0) :
    ((N * (1 - a)) ^ 2 + 0 ^ 2 + (N * (1 + a)) ^ 2) / (N * (1 - a) + 0 + N * (1 + a)) ^ 2
      = (1 + a ^ 2) / 2 :=
  schannel_levels_koide N a hN

example (a : ℝ) : (1 + a ^ 2) / 2 = 2 / 3 ↔ a ^ 2 = 1 / 3 := schannel_koide_point a

example (G : ℝ) : ((1 - G) / 2) ^ 2 - (G ^ 2 + 6 * G + 1) / 4 = -2 * G := pauli_block_det G

/-- info: 'FHQM.ideal_centres_koide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ideal_centres_koide

/-- info: 'FHQM.schannel_levels_koide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms schannel_levels_koide

example (s : ℝ) :
    ((s - 1) + (s - 5)) / 2 = s - 3 ∧ (s - 1) * (s - 5) - (s - 1) * (s - 1) = -4 * (s - 1) :=
  link_hermitian_part s

example (s : ℝ) : (∀ c : ℝ, (2 * s - 1) + c = (s + 1) + (s - 1) * c) ↔ s = 2 :=
  helicity_half_wave s

example (s : ℝ) (hs : 1 < s) : (s - 1) * (s - 3) / (2 * (s + 3) ^ 2) = 0 ↔ s = 3 :=
  pauli_tangent_slope s hs

example :
    ((0 : ℝ) ^ 2 + (3 - √3 / 2) ^ 2 + (3 + √3 / 2) ^ 2) / (0 + (3 - √3 / 2) + (3 + √3 / 2)) ^ 2
      = 13 / 24 :=
  one_channel_circular_koide

/-- info: 'FHQM.link_hermitian_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms link_hermitian_part

/-- info: 'FHQM.helicity_half_wave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms helicity_half_wave

/-- info: 'FHQM.pauli_tangent_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pauli_tangent_slope

/-- info: 'FHQM.one_channel_circular_koide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one_channel_circular_koide

example (ny nz : ℝ) : (1 + nz / 2) ^ 2 + (ny / 2) ^ 2 = 1 ↔ nz = -(ny ^ 2 + nz ^ 2) / 4 :=
  bloch_koide_curve ny nz

example (c : ℝ) :
    -(2 / 5) * (1 - c) + ((4 / 5) * (1 - c ^ 2) + (-(2 / 5) * (1 - c)) ^ 2) / 4
      = -(4 / 25) * (1 - c) ^ 2 :=
  osculating_axis_defect c

example (lam0 a b c d x : ℂ) :
    (a - x) * (d - x) - c * (lam0 + b) = x ^ 2 - (a + d) * x + (a * d - c * (lam0 + b)) :=
  exceptional_point_char lam0 a b c d x

example (κ : ℝ) :
    -(1 / 2 : ℂ) * ((2 * (κ : ℂ) + (κ : ℂ) ^ 2) + Complex.I * (κ : ℂ) ^ 2 / 2)
      = -(κ : ℂ) - (κ : ℂ) ^ 2 / 2 - Complex.I * (κ : ℂ) ^ 2 / 4 :=
  pauli_exceptional_element κ

example (s : ℝ) (hs : s + 3 ≠ 0) :
    (3 * (s - 1) / (s + 3)) ^ 2 - 12 * s / (s + 3) ^ 2
      = 3 * (3 * s - 1) * (s - 3) / (s + 3) ^ 2 :=
  link_discriminant_energy s hs

/-- info: 'FHQM.bloch_koide_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bloch_koide_curve

/-- info: 'FHQM.osculating_axis_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms osculating_axis_defect

/-- info: 'FHQM.exceptional_point_char' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exceptional_point_char

/-- info: 'FHQM.pauli_exceptional_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pauli_exceptional_element

/-- info: 'FHQM.link_discriminant_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms link_discriminant_energy

example (s r : ℝ) (hs : s + 3 ≠ 0) (hr : r ≠ 0) :
    2 + (5 * s - 3) / (2 * (s + 3)) + 9 * (s + 1) / (2 * r * (s + 3))
        = 9 * (s + 1) / (2 * (s + 3)) * (1 + 1 / r) ∧
      2 - 2 * ((5 * s - 3) / (2 * (s + 3))) = -3 * (s - 3) / (s + 3) :=
  ring_centres_any_energy s r hs hr

example (s h : ℝ) :
    (-(s - 1) * h ^ 2) * (5 - s) - ((s - 1) * h) * ((s - 1) * h) = -4 * (s - 1) * h ^ 2 :=
  pauli_block_any_energy s h

/-- info: 'FHQM.ring_centres_any_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ring_centres_any_energy

/-- info: 'FHQM.pauli_block_any_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pauli_block_any_energy

example (N s : ℝ) (hN : 2 < N) (hs : 1 < s) :
    (N - 4) * (2 * N * (s - 1)) / ((N - 2) * s + N) = 0 ↔ N = 4 :=
  simplex_zero_level N s hN hs

/-- info: 'FHQM.simplex_zero_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms simplex_zero_level
