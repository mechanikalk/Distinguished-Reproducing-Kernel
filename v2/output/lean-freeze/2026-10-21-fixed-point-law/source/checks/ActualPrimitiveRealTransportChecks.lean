import Drk.Papers.NoFreeParameters.ActualPrimitiveRealTransport

open Drk.FPL ActualPrimitiveRealTransport ActualPrimitiveContraction
open GlobalReturnSuccessor IntrinsicPhaseSuccessor KernelJetCarrier
open ProducedBoundaryResponse ActualGeneratorSector ActualBoundaryScalarReadout

example {compact : Bool} {Index : Type*} {s t : State compact Index}
    (hs : GluedAdmitted compact Index s) (ht : GluedAdmitted compact Index t)
    (U : Vec ≃ₗ[ℝ] Vec)
    (hmetric : ∀ x y, realPairing (U x) (U y) = realPairing x y)
    (hkernel : ∀ z w, kernel compact 3 (U z) (U w) = kernel compact 3 z w)
    (hq : U (producedAnchor s) = producedAnchor t) :
    U (primitiveVector s) = primitiveVector t :=
  primitiveVector_transport_real hs ht U hmetric hkernel hq

example {compact : Bool} {Index : Type*} {s t : State compact Index}
    (hs : GluedAdmitted compact Index s) (ht : GluedAdmitted compact Index t)
    (U : Vec ≃ₗ[ℝ] Vec)
    (hmetric : ∀ x y, realPairing (U x) (U y) = realPairing x y)
    (hkernel : ∀ z w, kernel compact 3 (U z) (U w) = kernel compact 3 z w)
    (hq : U (producedAnchor s) = producedAnchor t) (v : Vec) :
    scalarReadout t (U v) = scalarReadout s v :=
  scalarReadout_transport_real hs ht U hmetric hkernel hq v

example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (U : Vec ≃ₗ[ℝ] Vec)
    (hmetric : ∀ x y, realPairing (U x) (U y) = realPairing x y)
    (hkernel : ∀ z w, kernel compact 3 (U z) (U w) = kernel compact 3 z w)
    (hq : U (producedAnchor s) = producedAnchor s) :
    U (primitiveVector s) = primitiveVector s :=
  primitiveVector_fixed_of_real_boundary hs U hmetric hkernel hq

#print axioms actualJet_transport_real
#print axioms actualPlane_transport_real
#print axioms responseVector_transport_real
#print axioms primitiveVector_transport_real
#print axioms primitiveLine_transport_real
#print axioms scalarReadout_transport_real
#print axioms primitiveVector_fixed_of_real_boundary
#print axioms primitiveLine_preserved_of_real_boundary
