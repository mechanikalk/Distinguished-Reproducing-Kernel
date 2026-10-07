import Drk.Papers.NoFreeParameters.IntrinsicPresentationTransport

noncomputable section
open Matrix Drk.FPL.IntrinsicPresentationTransport
open Drk.FPL.IntrinsicPhaseSuccessor Drk.FPL.GlobalReturnSuccessor

#print axioms intrinsic_return_conjugacy
#print axioms intrinsic_return_intertwines
#print axioms intrinsic_label_conjugacy
#print axioms intrinsic_domain_conjugacy
#print axioms intrinsic_section_covariance
#print axioms intrinsic_presentation_covariance
#print axioms intrinsic_returned_kernel_covariance
#print axioms intrinsic_transport_determinant
#print axioms intrinsic_phase_covariance
#print axioms intrinsic_successor_covariance
#print axioms intrinsicStep_actual_successor

-- Non-real carried frame phase remains delta; it is not replaced by det Q=1.
-- This tests the existing actual state, all its fields and all indexed content.
example (compact : Bool) {Index : Type*}
    (s : State compact Index) (hs : ValidFrame s) :
    (intrinsicStep s.direction (Drk.FPL.CarriedAnchorFrame.companion s.phase s.direction)
      (asPacket compact Index s)).determinantPhase = s.phase := by
  rw [intrinsicStep_actual_successor compact s hs]
  rfl

-- The same all-section intertwining works in dimension three without a
-- dimension-two/quadratic premise. This is a transport test, not admission.
example (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U.conjTranspose * U = 1)
    (f : (Fin 3 → ℂ) → ℂ) :
    Drk.FPL.KernelSectionTransport.pullback
        (Drk.FPL.CommutatorSelection.tangentGenerator
          (U.mulVec ![1,0,0]) (U.mulVec ![0,1,0]))
        (Drk.FPL.KernelSectionTransport.pullback U f) =
      Drk.FPL.KernelSectionTransport.pullback U
        (Drk.FPL.KernelSectionTransport.pullback
          (Drk.FPL.CommutatorSelection.tangentGenerator ![1,0,0] ![0,1,0]) f) :=
  intrinsic_section_covariance U hU ![1,0,0] ![0,1,0] f
