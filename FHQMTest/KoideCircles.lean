import FHQM.KoideCircles
open FHQM

-- generalized Descartes: three circles and a line, all mutual products g ⇒ Q = g/(1+3g)
example (g x y z : ℝ) (hg : 1 + 3 * g ≠ 0) (hs : x + y + z ≠ 0)
    (h : (1 + 3 * g) * (x ^ 2 + y ^ 2 + z ^ 2) = g * (x + y + z) ^ 2) :
    koideQ x y z = g / (1 + 3 * g) := descartes_scale g x y z hg hs h
-- the explicit figure: all mutual products are -2/3
example : circProd kR kR (3 * kD ^ 2) = -2 / 3 := koide_config_outer
example : circProd 1 kR (kD ^ 2) = -2 / 3 := koide_config_inner
example : (kD * Real.cos 0 - kD * Real.cos (-(2 * Real.pi / 3))) ^ 2 +
    (kD * Real.sin 0 - kD * Real.sin (-(2 * Real.pi / 3))) ^ 2 = 3 * kD ^ 2 := by
  rw [koide_config_dist, show (0 : ℝ) - -(2 * Real.pi / 3) = 2 * Real.pi / 3 by ring,
    cos_two_pi_div_three]; ring
-- Koide for every viewpoint on the fourth circle
example (φ : ℝ) :
    koideQ (circPower (Real.cos φ) (Real.sin φ) (kD * Real.cos 0) (kD * Real.sin 0) kR)
      (circPower (Real.cos φ) (Real.sin φ) (kD * Real.cos (-(2 * Real.pi / 3)))
        (kD * Real.sin (-(2 * Real.pi / 3))) kR)
      (circPower (Real.cos φ) (Real.sin φ) (kD * Real.cos (-(4 * Real.pi / 3)))
        (kD * Real.sin (-(4 * Real.pi / 3))) kR) = 2 / 3 := koide_of_circles φ

/-- info: 'FHQM.koide_of_circles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms koide_of_circles
/-- info: 'FHQM.descartes_general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms descartes_general
