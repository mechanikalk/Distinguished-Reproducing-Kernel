import Drk.Papers.NoFreeParameters.StabilizerSectionDegeneracy

open Drk.FPL Matrix
open StabilizerSectionDegeneracy SectionFrameReconstruction
open SymmetricCandidateStates KernelSectionTransport KernelJetCarrier

#print axioms deriv_zero_of_even
#print axioms exists_coordinate_reversing_stabilizer
#print axioms transverse_label_zero
#print axioms label_eq_anchor_of_stabilizer_fixed
#print axioms frame_det_zero_of_stabilizer_fixed

/-- Regression on a finite superposition, not an assumed single kernel section:
every axis-supported finite packet inherits decoded collinearity from its
calculated whole-section symmetry, for either signed kernel. -/
example {n : ℕ} (hn : 2 < n) (a : Fin n) (compact : Bool) (p : ℕ)
    {Index : Type*} [Fintype Index] (c weights : Index → ℂ) :
    let f := ∑ i, weights i • kernelSection compact p (c i • coordinateAnchor a)
    labelFromSection p f = (labelFromSection p f a) • coordinateAnchor a := by
  dsimp only
  apply label_eq_anchor_of_stabilizer_fixed hn a p
  intro U _ _ hanchor
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, axis_section_fixed compact p U (coordinateAnchor a) hanchor]

/-- The even-curve argument covers an ordinary differentiable raw function,
independently of the kernel-section formula. -/
example : deriv (fun t : ℝ => (t : ℂ) ^ 2 + 3) 0 = 0 := by
  apply deriv_zero_of_even
  intro t
  simp
