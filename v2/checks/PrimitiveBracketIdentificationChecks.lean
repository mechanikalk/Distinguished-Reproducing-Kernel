import Drk.Papers.NoFreeParameters.PrimitiveBracketIdentification
import Drk.Papers.NoFreeParameters.PrimitiveLineFromBoundaryJet
import Drk.Papers.NoFreeParameters.QuaternionicPrimitiveEnergyTransport

open Drk.FPL PrimitiveBracketIdentification GlobalReturnSuccessor IntrinsicPhaseSuccessor
open KernelJetCarrier ActualPrimitiveContraction ProducedBoundaryResponse ActualGeneratorSector
open QuaternionicBoundaryObstruction QuaternionicGeneratorContraction

-- Positive energy in the candidate, not source nonvanishing alone, supplies J r ≠ 0.
example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) {z : Fin 3 → ℝ} (hz : z ≠ 0) :
    identification s (contraction (right (pure z))) (primitiveVector s) ≠ 0 := by
  rw [identification_primitive hs]
  exact QuaternionicPrimitiveEnergyTransport.contraction_nonzero hz

-- The constructed map cannot intertwine the same primitive line with a
-- genuine quaternionic boundary rotation that moves its nonzero image.
example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (U : Vec ≃ₗ[ℝ] Vec)
    (hmetric : ∀ x y, realPairing (U x) (U y) = realPairing x y)
    (hnull : ∀ x, ActualBoundaryJetDescent.actualJet s (U x) = 0 ↔
      ActualBoundaryJetDescent.actualJet s x = 0)
    (hq : U (producedAnchor s) = producedAnchor s) :
    verticalAction unitJ unitJ_normSq
        (identification s (contraction (right iUnit)) (primitiveVector s)) ≠
      identification s (contraction (right iUnit)) (U (primitiveVector s)) := by
  apply not_intertwines_of_moved_line hs _ U.toLinearMap
    (verticalAction unitJ unitJ_normSq).toLinearMap
  · exact PrimitiveLineFromBoundaryJet.primitiveLine_preserved_of_jet_nullspace
      hs U hmetric hnull hq (Submodule.subset_span (by simp))
  · exact QuaternionicPrimitiveEnergyTransport.unitJ_contraction_not_in_line

-- Reversing both primitive orientations DOES satisfy the single-vector equation.
example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (C : Fin 3 → ℝ) :
    (-LinearMap.id : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
        (identification s C (primitiveVector s)) =
      identification s C ((-LinearMap.id : Vec →ₗ[ℝ] Vec) (primitiveVector s)) := by
  apply (intertwines_iff hs C (-LinearMap.id) (-LinearMap.id) (-1) (by simp)).mpr
  simp

-- The fixed actual family identifies the produced readout before J is used.
example {compact : Bool} {Index : Type*}
    [TopologicalSpace (Kernel × State compact (Option Index))]
    [T2Space (Kernel × State compact (Option Index))]
    {s : State compact Index} (hs : GluedAdmitted compact Index s) (C : Fin 7 → ℝ)
    {y : Kernel × State compact (Option Index)}
    (hlim : (GeneratedSectionPresentations.presentations compact (Option Index)).StableAt
      Filter.atTop (ActualBoundaryMarker.enrich s) y) :
    identification s C (ProducedPrimitivePresentationTransport.primitiveReadout y) = C :=
  identification_of_limit hs C hlim

#print axioms coefficient_response
#print axioms coefficient_primitive
#print axioms identification_primitive
#print axioms identification_nonzero_iff
#print axioms intertwines_iff
#print axioms not_intertwines_of_moved_line
#print axioms bracket_identification_nonzero
#print axioms identification_of_limit
