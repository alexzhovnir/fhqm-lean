/-
Copyright (c) 2026 Oleksandr Zhovnirovych. All rights reserved.
-/
import FHQM.Koide

/-!
# The invariant angle as a flux through the generation triangle

Three states on a ring with Hermitian hopping `b·e^{iδ₁}, b·e^{iδ₂}, b·e^{iδ₃}` along the three
links. The individual link phases are gauge dependent; the spectrum sees only their sum
`Φ = δ₁ + δ₂ + δ₃` (the Aharonov–Bohm flux through the triangle):

* `flux_det`: `det (x - H₀) = x³ - 3 b² x - 2 b³ cos Φ`;
* `flux_root`: its roots are `2 b cos((Φ + 2πk)/3)`.

Hence in the three-fold parametrization `√mₖ = M (1 + √2 cos(θ + 2πk/3))` the invariant angle
`Θ = 3θ` is exactly this flux. (Interpretation; the mass matrix itself is not part of Lean.)
-/

namespace FHQM
open Complex

theorem flux_det (x b δ₁ δ₂ δ₃ : ℝ) :
    Matrix.det !![(x : ℂ), -b * exp (δ₁ * I), -b * exp (-(δ₃ * I));
      -b * exp (-(δ₁ * I)), x, -b * exp (δ₂ * I);
      -b * exp (δ₃ * I), -b * exp (-(δ₂ * I)), x] =
      ((x ^ 3 - 3 * b ^ 2 * x - 2 * b ^ 3 * Real.cos (δ₁ + δ₂ + δ₃) : ℝ) : ℂ) := by
  have h (δ : ℝ) : exp (δ * I) * exp (-(δ * I)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have hc : Complex.cos ((δ₁ : ℂ) + δ₂ + δ₃) =
      (exp (δ₁ * I) * exp (δ₂ * I) * exp (δ₃ * I) +
        exp (-(δ₁ * I)) * exp (-(δ₂ * I)) * exp (-(δ₃ * I))) / 2 := by
    rw [Complex.cos, ← exp_add, ← exp_add, ← exp_add, ← exp_add]
    ring_nf
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Matrix.empty_val', Matrix.cons_val_fin_one]
  push_cast
  rw [hc]
  linear_combination (-(b : ℂ) ^ 2 * x) * (h δ₁ + h δ₂ + h δ₃)

theorem flux_root (b Φ : ℝ) (k : ℤ) :
    (2 * b * Real.cos ((Φ + 2 * Real.pi * k) / 3)) ^ 3 -
      3 * b ^ 2 * (2 * b * Real.cos ((Φ + 2 * Real.pi * k) / 3)) - 2 * b ^ 3 * Real.cos Φ = 0 := by
  have h3 := Real.cos_three_mul ((Φ + 2 * Real.pi * k) / 3)
  rw [show 3 * ((Φ + 2 * Real.pi * k) / 3) = Φ + k * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi] at h3
  linear_combination (-2 * b ^ 3) * h3

end FHQM
