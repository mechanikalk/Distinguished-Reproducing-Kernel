import Drk.Papers.NoFreeParameters.KernelReturnRigidity

open Drk.FPL.KernelJetCarrier Drk.FPL.KernelReturnRigidity
open Filter Topology

#print axioms overlap_of_local_kernel_return
#print axioms unitary_of_local_kernel_return
#print axioms unitary_of_kernel_return
#print axioms kernel_return_iff_unitary
#print axioms kernel_defect_of_not_unitary

-- Both compact-dual chart expressions have the same exact necessary condition.
example (R : Matrix (Fin 2) (Fin 2) ℂ) :
    (∀ z w, kernel true 3 (R.mulVec z) (R.mulVec w) = kernel true 3 z w) ↔
      R.conjTranspose * R = 1 :=
  kernel_return_iff_unitary true 3 (by decide) R

example (R : Matrix (Fin 3) (Fin 3) ℂ) :
    (∀ z w, kernel false 4 (R.mulVec z) (R.mulVec w) = kernel false 4 z w) ↔
      R.conjTranspose * R = 1 :=
  kernel_return_iff_unitary false 4 (by decide) R

-- Near-origin equality suffices; no equality outside the physical chart is
-- assumed by the local endpoint.
example (R : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ᶠ z in 𝓝 (0 : Fin 2 → ℂ), ∀ᶠ w in 𝓝 (0 : Fin 2 → ℂ),
      kernel false 3 (R.mulVec z) (R.mulVec w) = kernel false 3 z w) :
    R.conjTranspose * R = 1 :=
  unitary_of_local_kernel_return false 3 (by decide) R h

-- Exponent zero loses the carrier information: even the zero matrix then
-- preserves the constant kernel. Thus p ≠ 0 cannot be silently discarded.
example (compact : Bool) (z w : Fin 2 → ℂ) :
    kernel compact 0 ((0 : Matrix (Fin 2) (Fin 2) ℂ).mulVec z)
      ((0 : Matrix (Fin 2) (Fin 2) ℂ).mulVec w) = kernel compact 0 z w := by
  cases compact <;> simp [kernel]

-- An actual failed Gram equation yields a literal kernel defect witness.
example : ∃ z w : Fin 1 → ℂ,
    kernel false 2 ((!![2] : Matrix (Fin 1) (Fin 1) ℂ).mulVec z)
      ((!![2] : Matrix (Fin 1) (Fin 1) ℂ).mulVec w) ≠ kernel false 2 z w := by
  apply kernel_defect_of_not_unitary false 2 (by decide)
  intro h
  have hi := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) h
  norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_one, map_ofNat] at hi
