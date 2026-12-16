import Drk.Papers.NoFreeParameters.TrivialCharacterProjection

noncomputable section
open Drk.FPL.TrivialCharacterProjection
open Drk.FPL.KernelJetCarrier

#print axioms conjugatePoint_involutive
#print axioms galois_involutive
#print axioms galois_add
#print axioms galois_smul
#print axioms galois_not_complex_linear
#print axioms trivialProjector_apply
#print axioms nontrivialProjector_apply
#print axioms galois_trivialProjector
#print axioms galois_nontrivialProjector
#print axioms projectors_sum
#print axioms trivialProjector_idempotent
#print axioms nontrivialProjector_idempotent
#print axioms projectors_complementary
#print axioms I_swaps_projectors
#print axioms overlap_conjugate
#print axioms kernel_conjugate
#print axioms galois_kernelSection
#print axioms boost_denominator_conjugate
#print axioms boost_projective_conjugate
#print axioms boost_pullback_conjugate
#print axioms boost_commutes_galois
#print axioms boost_commutes_projectors
#print axioms hamiltonian_anticommutes
#print axioms hamiltonian_swaps_projectors
#print axioms spectralConjugation_involutive
#print axioms spectral_reflection_commutes
#print axioms spectral_fixed_reflection_readout
#print axioms actual_gamma_reflection_on_fixed

-- This specializes the section identity to the actual degree-three kernel.
example (w : Fin 2 → ℂ) :
    galoisInvolution (kernelSection false 3 w) =
      kernelSection false 3 (conjugatePoint w) :=
  galois_kernelSection false 3 w

-- The finite real boost commutes with the real projector, with its actual
-- weighted pullback supplied rather than an abstract commutation assumption.
example (t : ℝ) (f : Section (Fin 2)) :
    trivialProjector (boostTransport t f) = boostTransport t (trivialProjector f) :=
  (boost_commutes_projectors t f).1
