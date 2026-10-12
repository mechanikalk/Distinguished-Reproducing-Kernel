import Drk.Papers.NoFreeParameters.ActualBoundaryPlaneExtension

open Drk.FPL ActualBoundaryPlaneExtension ActualBoundaryJetDescent
open GlobalReturnSuccessor IntrinsicPhaseSuccessor ActualBoundaryPhasePlane
open ActualGeneratorSector KernelJetCarrier ProducedBoundaryResponse
open QuaternionicPhaseCharacter
open QuaternionicPhaseEmbedding (circleEmbedding)

example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (v : actualPlane s) :
    actualJetEquiv hs v = actualJet s v := actualJetEquiv_apply hs v

example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (U : Vec ≃ₗ[ℝ] Vec)
    (hmetric : ∀ x y, realPairing (U x) (U y) = realPairing x y)
    (hkernel : ∀ z w, kernel compact 3 (U z) (U w) = kernel compact 3 z w)
    (hq : U (producedAnchor s) = producedAnchor s)
    {v : Vec} (hv : v ∈ actualPlane s) : U v = v :=
  actualPlane_pointwise_fixed_of_kernel_boundary hs U hmetric hkernel hq hv

example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s)
    (ρ : PhaseGroup →* (Vec ≃ₗ[ℝ] Vec))
    (hmetric : ∀ g x y, realPairing (ρ g x) (ρ g y) = realPairing x y)
    (hnull : ∀ g x, actualJet s (ρ g x) = 0 ↔ actualJet s x = 0)
    (hcircle : ∀ ζ : unitary ℂ,
      ρ (circleEmbedding ζ) (producedAnchor s) = (ζ : ℂ) • producedAnchor s) : False :=
  no_quaternionic_extension_preserving_actual_boundary hs ρ hmetric hnull hcircle

#print axioms actualJetEquiv_apply
#print axioms actualPlane_preserved_of_jet_nullspace
#print axioms actualPlane_pointwise_fixed_of_kernel_boundary
#print axioms no_quaternionic_extension_preserving_actual_boundary
