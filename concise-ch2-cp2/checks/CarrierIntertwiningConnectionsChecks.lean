import Drk.Papers.NoFreeParameters.CarrierIntertwiningConnections

open Drk.FPL.CarrierIntertwiningConnections

noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local instance : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H

-- The ambient Hilbert space is arbitrary: only the displayed finite carrier
-- is injected, and no surjectivity or finite-dimensional ambient assumption occurs.
example (Q : H →L[ℂ] H) (q : Matrix (Fin 3) (Fin 3) ℂ)
    (j : (Fin 3 → ℂ) →ₗ[ℝ] H) (hj : Function.Injective j)
    (hQ : Q * Q = ((-1 : ℝ) : ℂ) • 1)
    (hintertwine : ∀ v, Q (j v) = j (q.mulVec v)) : q * q = ((-1 : ℝ) : ℂ) • 1 :=
  quadratic_of_injective_intertwiner Q q (-1) hQ j hj hintertwine

#print axioms quadratic_of_injective_intertwiner
#print axioms quadratic_of_scalar_conclusions
#print axioms dimension_two_of_intertwined_commutator
#print axioms dimension_two_of_intertwined_balanced_generator
