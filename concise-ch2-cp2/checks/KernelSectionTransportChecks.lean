import Drk.Papers.NoFreeParameters.KernelSectionTransport

open Drk.FPL.KernelJetCarrier Drk.FPL.KernelSectionTransport
open Matrix

#print axioms overlap_adjoint
#print axioms kernel_unitary_invariant
#print axioms pullback_section
#print axioms pullback_jet
#print axioms weighted_section_transport
#print axioms weighted_jet_transport
#print axioms weighted_origin_section
#print axioms relative_jet_transport

private def swap2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

private theorem swap2_unitary : swap2.conjTranspose * swap2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [swap2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

-- A genuine off-diagonal action preserves both explicit kernels, not just
-- a chosen section or a projective representative.
example (z w : Fin 2 → ℂ) :
    kernel true 3 (swap2.mulVec z) (swap2.mulVec w) = kernel true 3 z w :=
  kernel_unitary_invariant true 3 swap2 swap2_unitary z w

example (z w : Fin 2 → ℂ) :
    kernel false 3 (swap2.mulVec z) (swap2.mulVec w) = kernel false 3 z w :=
  kernel_unitary_invariant false 3 swap2 swap2_unitary z w

-- Transport is dimension independent; the same calculation applies in CH3.
example (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U.conjTranspose * U = 1)
    (z w : Fin 3 → ℂ) :
    kernel false 4 (U.mulVec z) (U.mulVec w) = kernel false 4 z w :=
  kernel_unitary_invariant false 4 U hU z w

-- A nontrivial line character remains visible on the actual section.
example (z : Fin 2 → ℂ) :
    weightedAction Complex.I (1 : Matrix (Fin 2) (Fin 2) ℂ)
      (kernelSection true 3 0) z = Complex.I := by
  simp [weightedAction, pullback, kernelSection]

-- It cancels only when the inverse action on the source line is included.
example (v : Fin 2 → ℂ) :
    relativeHomAction Complex.I swap2
      (LinearMap.toSpanSingleton ℂ _ (jet 3 v)) =
      LinearMap.toSpanSingleton ℂ _ (jet 3 (swap2.mulVec v)) :=
  relative_jet_transport 3 Complex.I Complex.I_ne_zero swap2 v

-- Exact invariance requires the unitary hypothesis. Pure dilation alters
-- the noncompact kernel even with both points strictly inside the unit ball.
example :
    kernel false 1 (![1/2, 0] : Fin 2 → ℂ) ![1/2, 0] ≠
      kernel false 1 (![1/4, 0] : Fin 2 → ℂ) ![1/4, 0] := by
  norm_num [kernel, overlap, Fin.sum_univ_two, map_ofNat]
