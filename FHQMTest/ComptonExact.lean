import FHQM.ComptonExact

open Complex FHQM.ComptonExact

/-! Tests for `FHQM.ComptonExact`: the link operator from the Feynman rules at `s = 3`,
`u = 120°`; the defective spin–polarisation transfer along `ε tan(θ/2) = 1`; the singular `Γ₈`
block of the tetrahedron. -/

example (t : ℂ) (ht : t ^ 2 = 3) :
    linkFeynman t = ((1 + I) / 2) • !![(3 : ℂ), -1; 1, 1] := link_matrix t ht

example (t : ℂ) (ht : t ^ 2 = 3) :
    (linkFeynman t - (1 + I) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ^ 2 = 0 ∧
      linkFeynman t - (1 + I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 :=
  link_jordan_feynman t ht

example (r c q : ℂ) (h : c ^ 2 + q ^ 2 = 1) :
    (a11 r c q - a22 r c q) ^ 2 - 4 * a21 r c q ^ 2
      = 4 * q ^ 2 * ((r ^ 2 - 1) ^ 2 * q ^ 2 - 4 * r ^ 2 * c ^ 2) * (r * c - I * q) ^ 2 :=
  link_discriminant r c q h

example (r c q : ℝ) (h : c ^ 2 + q ^ 2 = 1)
    (hcurve : (r ^ 2 - 1) ^ 2 * q ^ 2 = 4 * r ^ 2 * c ^ 2) (hr : r ^ 2 ≠ 1) (hq : q ≠ 0) :
    N r c q * N r c q = 0 ∧ N r c q ≠ 0 :=
  link_jordan r c q h hcurve hr hq

example (r t : ℝ) (ht : t ^ 2 = 2) : (gamma8 r t).det = 0 := gamma8_det r t ht

example (r t x : ℝ) (ht : t ^ 2 = 2) :
    (gamma8 r t - x • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det
      = -x * (x + 4 * (r ^ 2 - 1)) * (x - 4 * (r ^ 2 + 3)) :=
  gamma8_charpoly r t x ht

/-- info: 'FHQM.ComptonExact.link_jordan_feynman' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms link_jordan_feynman

/-- info: 'FHQM.ComptonExact.link_jordan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms link_jordan

/-- info: 'FHQM.ComptonExact.gamma8_charpoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gamma8_charpoly

example (e : ℝ) (he : 0 < e) : epRatio (1 / e) = epRatio e := epRatio_symm e he
example (e : ℝ) (he : 0 < e) : epRatio e ≤ 3 := epRatio_le_three e he
example : epRatio 1 = 3 := epRatio_one

/-- info: 'FHQM.ComptonExact.ep_line_tangency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ep_line_tangency

/-- info: 'FHQM.ComptonExact.epRatio_le_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms epRatio_le_three

/-- info: 'FHQM.ComptonExact.golden_sq_add_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms golden_sq_add_inv

example : jwN * jwN = 0 := jwN_sq
example : jwN ≠ 0 := jwN_ne

/-- info: 'FHQM.ComptonExact.jwN_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms jwN_sq

/-- info: 'FHQM.ComptonExact.jwMap_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms jwMap_factor
