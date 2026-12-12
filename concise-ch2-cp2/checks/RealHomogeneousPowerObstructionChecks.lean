import Drk.Papers.NoFreeParameters.RealHomogeneousPowerObstruction

noncomputable section
open MeasureTheory
open Drk.FPL.RealHomogeneousPowerObstruction

-- Even degree two is covered; the argument does not rely on oddness.
example {Ω : Type*} (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (label : Ω → Fin 2 → ℝ)
    (hrep : ∀ x y : Fin 2 → ℝ,
      L (fun z => kernel 2 x (label z) * kernel 2 (label z) y) = kernel 2 x y) :
    False := no_linear_reproduction 2 (by decide) L label hrep

-- Every natural degree above one is excluded with the same arbitrary labels.
example {Ω : Type*} (n : ℕ) (L : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (label : Ω → Fin 2 → ℝ)
    (hrep : ∀ x y : Fin 2 → ℝ,
      L (fun z => kernel (n + 2) x (label z) * kernel (n + 2) (label z) y) =
        kernel (n + 2) x y) : False :=
  no_linear_reproduction (n + 2) (by omega) L label hrep

#print axioms no_linear_reproduction
#print axioms no_ambient_linear_reproduction
#print axioms no_reproducing_measure
#print axioms no_ambient_reproducing_measure

end
