import FHQM.KoideFlux
open FHQM

-- the spectrum of the three-site ring depends on the link phases only through the total flux
example (x b δ₁ δ₂ δ₃ : ℝ) :
    Matrix.det !![(x : ℂ), -b * Complex.exp (δ₁ * Complex.I), -b * Complex.exp (-(δ₃ * Complex.I));
      -b * Complex.exp (-(δ₁ * Complex.I)), x, -b * Complex.exp (δ₂ * Complex.I);
      -b * Complex.exp (δ₃ * Complex.I), -b * Complex.exp (-(δ₂ * Complex.I)), x] =
      ((x ^ 3 - 3 * b ^ 2 * x - 2 * b ^ 3 * Real.cos (δ₁ + δ₂ + δ₃) : ℝ) : ℂ) :=
  flux_det x b δ₁ δ₂ δ₃
example (b Φ : ℝ) (k : ℤ) :
    (2 * b * Real.cos ((Φ + 2 * Real.pi * k) / 3)) ^ 3 -
      3 * b ^ 2 * (2 * b * Real.cos ((Φ + 2 * Real.pi * k) / 3)) - 2 * b ^ 3 * Real.cos Φ = 0 :=
  flux_root b Φ k

/-- info: 'FHQM.flux_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms flux_det
