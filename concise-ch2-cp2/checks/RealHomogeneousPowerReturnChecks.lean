import Drk.Papers.NoFreeParameters.RealHomogeneousPowerReturn

noncomputable section
open MeasureTheory Drk.DRK
open Drk.FPL.RealHomogeneousPowerObstruction
open Drk.FPL.RealHomogeneousPowerReturn
open scoped BigOperators

-- Degree and dimension vary independently, including even degrees.
example {Ω S : Type*} [MeasurableSpace Ω] (p : ℕ) (hp : 2 ≤ p)
    (μ : Measure Ω) (label : Ω → Fin 2 → ℝ)
    (kernelIn : S → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ)
    (extra : S → Prop) (next : S → S)
    (D : (proposal p (0 : Fin 2) μ label kernelIn extra next).AdmittedDomain)
    (s : S) : ¬ D.admitted s :=
  admitted_empty p hp 0 1 (by decide) μ label kernelIn extra next D s

-- This is the manuscript's n+1-degree family before dimension selection.
example {Ω S : Type*} [MeasurableSpace Ω] (n : ℕ) (hn : 1 ≤ n)
    (μ : Measure Ω) (label : Ω → Fin (n + 1) → ℝ)
    (kernelIn : S → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ)
    (extra : S → Prop) (next : S → S)
    (D : (proposal (n + 1) (0 : Fin (n + 1))
      μ label kernelIn extra next).AdmittedDomain) (s : S) : ¬ D.admitted s :=
  dimension_degree_admitted_empty n hn μ label kernelIn extra next D s

-- Boundary cases explain the sharp degree and coordinate restrictions.
-- Degree zero also reproduces with one sample of unit mass.
example {ι : Type*} [Fintype ι] [DecidableEq ι] (x y z : ι → ℝ) :
    ambientKernel 0 x z * ambientKernel 0 z y = ambientKernel 0 x y := by
  simp [ambientKernel]

-- Degree one does reproduce by finite point sampling on a coordinate basis.
example {ι : Type*} [Fintype ι] [DecidableEq ι] (x y : ι → ℝ) :
    (∑ i, ambientKernel 1 x (Pi.single i 1) *
      ambientKernel 1 (Pi.single i 1) y) = ambientKernel 1 x y := by
  simp [ambientKernel, Pi.single_apply, mul_ite, ite_mul]

-- A one-coordinate carrier reproduces every degree with the single sample 1.
example (p : ℕ) (x y : Fin 1 → ℝ) :
    ambientKernel p x (fun _ => 1) * ambientKernel p (fun _ => 1) y =
      ambientKernel p x y := by
  simp [ambientKernel, mul_pow]

#print axioms ambientKernel_ne_zero
#print axioms no_transition
#print axioms admitted_empty
#print axioms no_branch
#print axioms dimension_degree_admitted_empty

end
