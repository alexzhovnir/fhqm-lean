import FHQM.KoideExtremal
open FHQM Complex ComplexConjugate MeasureTheory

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

example (k₀ f t : ℝ) : f * (2 * k₀ * t - f * t ^ 2) = k₀ ^ 2 - (k₀ - f * t) ^ 2 :=
  leg_trajectory k₀ f t

example (k₀ f : ℝ) (hk : 0 < k₀) :
    (f * 0 = k₀ ^ 2 - 1 ^ 2 ∧ f * 1 = k₀ ^ 2 - 0 ^ 2) ↔ (k₀ = 1 ∧ f = 1) := leg_inscribed_iff k₀ f hk

example (k : ℝ) (h0 : 0 ≤ k) (h1 : k ≤ 1) : (1 - k ^ 2) ^ 2 + k ^ 2 ≤ 1 := leg_inside_circle k h0 h1

example : ∫ k in (0 : ℝ)..1, (1 - k ^ 2) = 2 / 3 := cell_area_parabola

example : ∫ k in (0 : ℝ)..1, √(1 - k ^ 2) = Real.pi / 4 := cell_area_circle

/-- info: 'FHQM.cell_area_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cell_area_circle

/-- info: 'FHQM.leg_inscribed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms leg_inscribed_iff

example (r : ℚ) (hr : r ≠ 0) (n : ℕ) (hn : 0 < n) :
    Complex.exp (I * (((r : ℝ) * (n : ℝ) : ℝ) : ℂ)) ≠ 1 := rational_radian_infinite_order r hr n hn

example (n : ℕ) (hn : 0 < n) : Complex.exp (I * (((2 / 3 : ℝ) * (n : ℝ) : ℝ) : ℂ)) ≠ 1 :=
  lepton_twist_infinite_order n hn

example : Irrational (1 / (2 * Real.pi)) := unit_cell_not_commensurate

/-- info: 'FHQM.rational_radian_infinite_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rational_radian_infinite_order

example (θ φ₀ : ℝ) (h : Real.cos φ₀ ≠ 0) :
    1 + Real.cos θ / Real.cos φ₀ =
      2 * Real.cos ((θ + φ₀) / 2) * Real.cos ((θ - φ₀) / 2) / Real.cos φ₀ :=
  brannen_weak_value θ φ₀ h

example (θ : ℝ) :
    1 + √2 * Real.cos θ =
      2 * √2 * Real.cos (Real.pi / 8 + θ / 2) * Real.cos (Real.pi / 8 - θ / 2) :=
  koide_product_form θ

example (θ φ₀ : ℝ) (h : Real.cos φ₀ ≠ 0) :
    (Real.cos (-φ₀ / 2) * Real.cos (θ / 2) + Real.sin (-φ₀ / 2) * Real.sin (θ / 2)) *
        (Real.cos (θ / 2) * Real.cos (φ₀ / 2) + Real.sin (θ / 2) * Real.sin (φ₀ / 2)) /
      (Real.cos (-φ₀ / 2) * Real.cos (φ₀ / 2) + Real.sin (-φ₀ / 2) * Real.sin (φ₀ / 2)) =
      (1 + Real.cos θ / Real.cos φ₀) / 2 := trine_weak_value θ φ₀ h

example (c : ℝ) (hc : c ≠ 0) : (1 + (1 / c) ^ 2 / 2) / 3 = 2 / 3 ↔ c ^ 2 = 1 / 2 :=
  weak_koide_iff c hc

example (θ φ₀ : ℝ) :
    (1 + Real.cos θ / Real.cos φ₀) / 3 + (1 + Real.cos (θ + 2 * Real.pi / 3) / Real.cos φ₀) / 3 +
      (1 + Real.cos (θ + 4 * Real.pi / 3) / Real.cos φ₀) / 3 = 1 := trine_weak_sum θ φ₀

/-- info: 'FHQM.trine_weak_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms trine_weak_value

/-- info: 'FHQM.weak_koide_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms weak_koide_iff

example (α β : ℝ) :
    (√(2 / 3) * Real.cos α) * (√(2 / 3) * Real.cos β) =
      (Real.cos (α - β) + Real.cos (α + β)) / 3 := cartan_product α β

example :
    ((1 + 1 / √3) ^ 2 + 0 ^ 2 + (1 - 1 / √3) ^ 2) / ((1 + 1 / √3) + 0 + (1 - 1 / √3)) ^ 2 = 2 / 3 :=
  spin_one_zeeman_koide

/-- info: 'FHQM.cartan_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cartan_product

/-- info: 'FHQM.massless_cartan_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms massless_cartan_pair

example (x : ℝ) : 1 / (1 + Real.sinh x ^ 2) = 1 / Real.cosh x ^ 2 := leg_modulus_lobachevsky x

example (k₀ x : ℝ) (h : Real.cosh (2 * x) = 1 + 2 * k₀ ^ 2) : Real.cosh x ^ 2 = 1 + k₀ ^ 2 :=
  shear_half_distance k₀ x h

example (x : ℝ) (h : Real.sinh x = 1) :
    1 / Real.cosh x ^ 2 = 1 / 2 ∧ Real.arctan (Real.sinh x) = Real.pi / 4 := koide_gudermannian x h

example : Real.arsinh 1 = Real.log (1 + √2) := koide_distance

/-- info: 'FHQM.koide_gudermannian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms koide_gudermannian

example (ψ : ℝ → ℂ) (k k₀ : ℝ) :
    Complex.exp (I * (k₀ * (k : ℂ) ^ 2)) * legShift (k₀ ^ 2) (legEvolve k₀ (legBoost k₀ ψ)) k =
      Complex.exp (-(I * (k₀ ^ 3 / 3))) * ψ k := leg_cycle ψ k k₀

example (k₀ m2 : ℝ) : -(k₀ ^ 3 / 3) + ((m2 + k₀ ^ 2) * k₀ - m2 * k₀) = 2 / 3 * k₀ ^ 3 :=
  leg_cycle_geometric k₀ m2

/-- info: 'FHQM.leg_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms leg_cycle
