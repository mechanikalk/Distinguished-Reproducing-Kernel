import Drk.Papers.NoFreeParameters.RealReproductiveScalar

noncomputable section
open Drk.DRK Drk.FPL RealReproductiveScalar Filter Topology

-- Test the real chart calculations only. This structural proposal is not
-- asserted to satisfy the full reproductive datum or to be a primitive model.
private def testProposal : ClosureProposal ℝ ℝ where
  kernel := 1
  kernel_ne_zero := one_ne_zero
  properlyCarries := fun _ _ => True
  action := fun x => some (1, x)

private theorem successor_id : testProposal.successor = id := by
  funext x
  simp [testProposal, ClosureProposal.successor]

-- Nonzero scalar response is supplied by the actual metric derivative.
example : HasDerivAt (fun t : ℝ => scalar testProposal 0 2 (2 * t)) 4 0 := by
  have hf : DifferentiableAt ℝ testProposal.successor 0 := by
    rw [successor_id]
    exact differentiableAt_id
  have hm : ∀ᶠ x in 𝓝 (0 : ℝ),
      ‖testProposal.successor x - testProposal.successor 0‖ = ‖x - 0‖ := by
    simp [successor_id]
  have hc : HasDerivAt (fun t : ℝ => 2 * t) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
  have h := (scalar_witness_of_metric testProposal hf hm (by norm_num) hc
    (by norm_num)).1
  norm_num at h
  exact h

-- A symmetry can fix the base state while moving the chosen input variation.
-- The readout is then covariant as a family but not a fixed scalar functional.
example : ¬ ∀ w : ℝ, readout testProposal 0 1 (-w) = readout testProposal 0 1 w := by
  have hf : DifferentiableAt ℝ testProposal.successor 0 := by
    rw [successor_id]
    exact differentiableAt_id
  have hm : ∀ᶠ x in 𝓝 (0 : ℝ),
      ‖testProposal.successor x - testProposal.successor 0‖ = ‖x - 0‖ := by
    simp [successor_id]
  have h := readout_invariant_iff_variation_fixed testProposal
    (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ)
    (by intro x; simp [successor_id]) (s := 0) (by simp) hf hm 1
  intro hi
  have hh := h.mp hi
  norm_num at hh

#print axioms scalar_curve_derivative
#print axioms scalar_witness_of_metric
#print axioms admitted_scalar_witness
#print axioms response_transport
#print axioms scalar_transport
#print axioms readout_invariant_iff_variation_fixed
#print axioms recursive_scalar_witness
