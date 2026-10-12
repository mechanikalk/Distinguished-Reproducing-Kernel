import Drk.Papers.NoFreeParameters.PrimitiveLineFromBoundaryJet

open Drk.FPL PrimitiveLineFromBoundaryJet ActualPrimitiveContraction
open GlobalReturnSuccessor IntrinsicPhaseSuccessor ProducedBoundaryResponse
open ActualBoundaryPhasePlane ActualBoundaryJetDescent ActualGeneratorSector

example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) {v : Vec} :
    v ∈ Submodule.span ℝ {primitiveVector s} ↔
      v ∈ actualPlane s ∧ realPairing v (producedAnchor s) = 0 :=
  primitive_line_iff_plane_radial_orthogonal hs

example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (U : Vec ≃ₗ[ℝ] Vec)
    (hmetric : ∀ x y, realPairing (U x) (U y) = realPairing x y)
    (hnull : ∀ x, actualJet s (U x) = 0 ↔ actualJet s x = 0)
    (hq : U (producedAnchor s) = producedAnchor s)
    {v : Vec} (hv : v ∈ Submodule.span ℝ {primitiveVector s}) :
    U v ∈ Submodule.span ℝ {primitiveVector s} :=
  primitiveLine_preserved_of_jet_nullspace hs U hmetric hnull hq hv

#print axioms primitive_line_iff_plane_radial_orthogonal
#print axioms primitiveLine_preserved_of_jet_nullspace
