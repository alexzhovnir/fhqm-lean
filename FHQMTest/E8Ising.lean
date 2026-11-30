import FHQM.E8Ising
open FHQM

-- the graph is the E₈ Dynkin diagram: A = 2 - (Cartan matrix of E₈), up to relabelling
example : ∀ i j : Fin 8,
    (CartanMatrix.E 8 (e8Label i) (e8Label j) : ℤ) = (if i = j then 2 else 0) - e8AdjZ i j :=
  e8Adj_eq_cartan
example : Function.Bijective e8Label := e8Label_bijective
-- Zamolodchikov's masses are an eigenvector with eigenvalue 2cos(π/30) (Coxeter number 30)
example : e8Adj.mulVec zam = (2 * Real.cos (Real.pi / 30)) • zam := zam_eigen
-- same statement for the Cartan matrix: eigenvalue 2 - 2cos(π/30)
example : (2 • (1 : Matrix (Fin 8) (Fin 8) ℝ) - e8Adj).mulVec zam =
    (2 - 2 * Real.cos (Real.pi / 30)) • zam := zam_cartan_eigen
example : ∀ i, 0 < zam i := zam_pos
-- no free parameters: the eigenvector is unique up to scale
example (v : Fin 8 → ℝ) (hv : e8Adj.mulVec v = (2 * Real.cos (Real.pi / 30)) • v) :
    v = v 0 • zam := e8_eigen_unique hv
-- the golden ratio: m₂ / m₁ = φ
example : zam 1 / zam 0 = phi := zam_ratio_phi
example : zam 0 = 1 := rfl

/-- info: 'FHQM.zam_eigen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zam_eigen
/-- info: 'FHQM.e8_eigen_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms e8_eigen_unique
/-- info: 'FHQM.zam_ratio_phi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zam_ratio_phi

-- the whole E₈ spectrum is four masses times {1, φ}
example : zam 1 = phi * zam 0 ∧ zam 5 = phi * zam 2 ∧ zam 6 = phi * zam 3 ∧ zam 7 = phi * zam 4 :=
  zam_golden_pairs
/-- info: 'FHQM.zam_golden_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zam_golden_pairs
