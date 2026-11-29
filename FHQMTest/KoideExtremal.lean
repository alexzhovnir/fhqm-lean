import FHQM.KoideExtremal
open FHQM Complex ComplexConjugate

/-! Koide's value as an extremum: maximal imaginarity, maximal discriminant. -/

example (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) : 6 * √3 * (a * c * (c - a)) ≤ (a + c) ^ 3 :=
  cubic_bound a c ha hc

example (p q r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : p + q + r = 3) :
    (q - p) * (r - p) * (r - q) ≤ 3 * √3 / 2 := discriminant_max p q r hp hq hr hs

example (x y : ℝ) (h0 : 0 ≤ 1 + 2 * x) (h1 : 0 ≤ 1 - x - √3 * y) (h2 : 0 ≤ 1 - x + √3 * y) :
    3 * x ^ 2 * y - y ^ 3 ≤ 1 / 4 := imaginarity_max x y h0 h1 h2

example (b : ℂ) (h0 : 0 ≤ 1 + 2 * b.re) (h1 : 0 ≤ 1 + 2 * (b * omega).re)
    (h2 : 0 ≤ 1 + 2 * (b * omega ^ 2).re) : (b ^ 3).im ≤ 1 / 4 := bargmann_im_max b h0 h1 h2

example (p q r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : p + q + r = 3)
    (he : (q - p) * (r - p) * (r - q) = 3 * √3 / 2) :
    p ^ 2 + q ^ 2 + r ^ 2 = 6 ∧ p * q * r = 0 := discriminant_max_eq p q r hp hq hr hs he

example (x y : ℝ) (h0 : 0 ≤ 1 + 2 * x) (h1 : 0 ≤ 1 - x - √3 * y) (h2 : 0 ≤ 1 - x + √3 * y)
    (he : 3 * x ^ 2 * y - y ^ 3 = 1 / 4) :
    x ^ 2 + y ^ 2 = 1 / 2 ∧ x ^ 3 - 3 * x * y ^ 2 = 1 / 4 := imaginarity_max_eq x y h0 h1 h2 he

example : (spinEta ^ 3).im = 1 / 4 := spinEta_imaginarity

example : √2 / 4 * Real.sin (2 / 3) < 1 / 4 := lepton_imaginarity_below

/-- info: 'FHQM.discriminant_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms discriminant_max

/-- info: 'FHQM.imaginarity_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms imaginarity_max

/-- info: 'FHQM.bargmann_im_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bargmann_im_max

/-- info: 'FHQM.discriminant_max_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms discriminant_max_eq

/-- info: 'FHQM.imaginarity_max_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms imaginarity_max_eq

example : (3 - √3) ^ 2 - 6 * (3 - √3) + 6 = 0 ∧ (3 + √3) ^ 2 - 6 * (3 + √3) + 6 = 0 :=
  laguerre_three_zeros

example (N : ℝ) :
    N * ((N * (N - 1)) ^ 2 - 2 * (N * (N - 1) ^ 2 * (N - 2) / 2)) = 2 * (N * (N - 1)) ^ 2 :=
  laguerre_mode_purity N

example (u v w : ℝ) (h1 : u + v + w = 12) (h2 : u * v + v * w + w * u = 36) :
    2 * (0 ^ 2 + u ^ 2 + v ^ 2 + w ^ 2) = (0 + u + v + w) ^ 2 := descartes_from_laguerre u v w h1 h2

example :
    2 * (3 / 2 * (3 - √3)) ^ 2 - 18 * (3 / 2 * (3 - √3)) + 27 = 0 ∧
      2 * (3 / 2 * (3 + √3)) ^ 2 - 18 * (3 / 2 * (3 + √3)) + 27 = 0 := hydrogen_3s_nodes

/-- info: 'FHQM.lepton_imaginarity_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lepton_imaginarity_below

example :
    1 + √2 * Real.cos (Real.pi / 6) = 1 + √2 * √3 / 2 ∧
      1 + √2 * Real.cos (Real.pi / 6 + 2 * Real.pi / 3) = 1 - √2 * √3 / 2 ∧
      1 + √2 * Real.cos (Real.pi / 6 + 4 * Real.pi / 3) = 1 := koide_equal_spacing

example : Real.pi / 2 - (2 / 3 + Real.pi / 4) = Real.pi / 4 - 2 / 3 := brannen_common_deficit

/-- info: 'FHQM.koide_equal_spacing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms koide_equal_spacing
