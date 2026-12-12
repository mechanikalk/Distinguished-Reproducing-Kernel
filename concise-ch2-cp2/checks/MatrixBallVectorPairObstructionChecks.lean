import Drk.Papers.NoFreeParameters.MatrixBallVectorPairObstruction

open Drk.FPL Drk.FPL.MatrixBallVectorPairObstruction

example (R : Matrix Index Index ℂ)
    (h : ∀ z w, compactKernel (R.mulVec z) (R.mulVec w) = compactKernel z w) :
    R.conjTranspose * R = 1 := unitary_of_kernel_return R h

example (u v : Coordinate) (hne : CommutatorSelection.tangentGenerator u v ≠ 0) :
    ¬ (∀ z w,
      compactKernel ((CommutatorSelection.tangentGenerator u v).mulVec z)
        ((CommutatorSelection.tangentGenerator u v).mulVec w) = compactKernel z w) := by
  simpa [BackwardReturnSelection.twoTerm] using
    no_flat_pair_twoTerm_return u v hne (a := 0) (b := 1) (by norm_num)

#print axioms compact_first_derivative
#print axioms overlap_of_kernel_return
#print axioms unitary_of_kernel_return
#print axioms no_flat_pair_twoTerm_return
#print axioms no_flat_pair_quarter_return
#print axioms flat_pair_kills_probe
#print axioms missed_probe_kernel
#print axioms flat_pair_probe_defect
