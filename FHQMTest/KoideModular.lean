import FHQM.KoideModular
open FHQM Complex Matrix ComplexConjugate

/-! The lepton elliptic curve, the binary tetrahedral element, the tetrahedral modular forms. -/

example (a r δ : ℝ) (ha : a ≠ 0) (hr : r ≠ 0) :
    (a * (1 + r * Real.cos (δ + 4 * Real.pi / 3)) - a * (1 + r * Real.cos (δ + 2 * Real.pi / 3))) /
        (a * (1 + r * Real.cos δ) - a * (1 + r * Real.cos (δ + 2 * Real.pi / 3))) =
      Real.sin δ / Real.sin (δ + Real.pi / 3) := legendre_brannen a r δ ha hr

/-- info: 'FHQM.legendre_brannen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms legendre_brannen

example (δ l : ℝ) (hc : Real.cos δ ≠ 0) (h : l * Real.sin (δ + Real.pi / 3) = Real.sin δ) :
    Real.tan δ * (2 - l) = √3 * l := tan_of_legendre δ l hc h

example (e₁ e₂ e₃ : ℝ) (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₁₃ : e₁ ≠ e₃) :
    jLegendre ((e₂ - e₃) / (e₁ - e₃)) = jRoots e₁ e₂ e₃ := jLegendre_eq_jRoots e₁ e₂ e₃ h₁₂ h₂₃ h₁₃

example (a b e₁ e₂ e₃ : ℝ) (ha : a ≠ 0) :
    jRoots (a * e₁ + b) (a * e₂ + b) (a * e₃ + b) = jRoots e₁ e₂ e₃ := jRoots_affine a b e₁ e₂ e₃ ha

example (δ : ℝ) :
    jRoots (Real.cos δ) (Real.cos (δ + 2 * Real.pi / 3)) (Real.cos (δ + 4 * Real.pi / 3)) =
      1728 / Real.sin (3 * δ) ^ 2 := jRoots_cos δ

example (a δ : ℝ) (ha : a ≠ 0) :
    jRoots (a * (1 + √2 * Real.cos δ)) (a * (1 + √2 * Real.cos (δ + 2 * Real.pi / 3)))
        (a * (1 + √2 * Real.cos (δ + 4 * Real.pi / 3))) = 1728 / Real.sin (3 * δ) ^ 2 :=
  lepton_j a δ ha

/-- info: 'FHQM.lepton_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lepton_j

example (a c : ℝ) : (a ^ 2 + (a + c) ^ 2 + c ^ 2) / 2 = a ^ 2 + a * c + c ^ 2 :=
  eisenstein_jacobi a c

example (a c s : ℝ) (hs : s ^ 2 = 2 * (a ^ 2 + a * c + c ^ 2)) (h0 : s ≠ 0) :
    koideQ (s + (a + 2 * c)) (s + (a - c)) (s - (2 * a + c)) = 2 / 3 := koide_theta_form a c s hs h0

example (a c s : ℝ) :
    ((s + (a - c)) - (s - (2 * a + c))) / ((s + (a + 2 * c)) - (s - (2 * a + c))) = a / (a + c) :=
  theta_legendre a c s

/-- info: 'FHQM.koide_theta_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms koide_theta_form

example : modA * modA * modA = !![2 + 2 * I, 0; 0, 2 + 2 * I] := modA_cube

example : modST * modST * modST = 1 := modST_cube

/-- info: 'FHQM.modST_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms modST_cube

example :
    modA * spinProj (0, 0, 1) * modAᴴ = (2 : ℂ) • spinProj (1, 0, 0) ∧
      modA * spinProj (1, 0, 0) * modAᴴ = (2 : ℂ) • spinProj (0, -1, 0) ∧
      modA * spinProj (0, -1, 0) * modAᴴ = (2 : ℂ) • spinProj (0, 0, 1) := modA_cycle

/-- info: 'FHQM.modA_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms modA_cycle

example (t : ℂ) :
    1 + -(t ^ 2) / 2 + t = conicG t ∧
      1 + -(t ^ 2) / 2 * omega + t * omega ^ 2 = conicG (t * omega ^ 2) ∧
      1 + -(t ^ 2) / 2 * omega ^ 2 + t * omega = conicG (t * omega) := level3_eigen t

example (x y : ℝ) :
    Complex.normSq (conicG ⟨x, y⟩) =
      (3 * (x ^ 2 + y ^ 2 + 2) ^ 2 - (x ^ 2 + y ^ 2 + 4 * x - 2) ^ 2) / 8 := conicG_normSq x y

example (x y : ℝ) :
    Complex.normSq (conicG ⟨x, y⟩) + Complex.normSq (conicG (⟨x, y⟩ * omega)) +
      Complex.normSq (conicG (⟨x, y⟩ * omega ^ 2)) = 3 / 4 * (x ^ 2 + y ^ 2 + 2) ^ 2 :=
  conicG_sum x y

example (x y : ℝ) :
    Complex.normSq (conicG ⟨x, y⟩) ≤
      Complex.normSq (conicG (⟨x, y⟩ * omega)) + Complex.normSq (conicG (⟨x, y⟩ * omega ^ 2)) :=
  conicG_triangle x y

/-- info: 'FHQM.conicG_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms conicG_triangle
