import FHQM.KoideGenerations
open FHQM

/-! The lepton numbers as functions of the number of generations. -/

example (t : ℝ) : polyW 3 t = airyW t := polyW_three t

example (N : ℕ) (hN : N ≠ 0) : polyW N 1 = -(((N : ℝ) - 1) / N) := polyW_one N hN

example (N : ℕ) (hN : N ≠ 0) (t : ℝ) : HasDerivAt (polyW N) (t ^ (N - 1) - 1) t :=
  polyW_hasDerivAt N hN t

example (N : ℝ) (h : N ≠ 1) : 1 / (N - 1) = 1 / 2 ↔ N = 3 := generations_koide N h

example (N : ℝ) (h : 1 < N) : (1 + 2 * (1 / (N - 1))) / N = (N - 1) / N ↔ N = 3 :=
  generations_flux_eq_Q N h

example (N : ℝ) (h : 1 < N) : (N - 1) / N = (N ^ 2 - 1) / (4 * N) ↔ N = 3 :=
  generations_casimir N h

example (N : ℝ) (h : 0 < N) : (N - 1) / N = 2 / N ↔ N = 3 := generations_chebyshev N h

example (n : ℝ) (h : 0 < n) : 2 * n / (n + 2) = 2 / 3 ↔ n = 1 := virial_linear n h

/-- info: 'FHQM.generations_flux_eq_Q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms generations_flux_eq_Q

/-- info: 'FHQM.generations_casimir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms generations_casimir

/-- info: 'FHQM.polyW_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms polyW_hasDerivAt

example (s : ℝ) : airyW s = 2 / 3 - 4 * csPoly ((1 + s) / 2) := airyW_cs s

example (s : ℝ) : 3 * ((1 + s) / 2) ^ 2 - 2 * ((1 + s) / 2) ^ 3 = 1 / 2 - 3 / 4 * airyW s :=
  cs_number s

example (Φ : ℝ) : 1 / 2 - 3 / 4 * (2 / 3 * Real.cos Φ) = Real.sin (Φ / 2) ^ 2 := cs_level Φ

/-- info: 'FHQM.cs_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cs_level
