import Drk.Papers.NoFreeParameters.SpecifiedPresentationPrimitive

open Drk.FPL Filter Topology GlobalReturnSuccessor IntrinsicPhaseSuccessor
open KernelJetCarrier ActualBoundaryMarker ProducedBoundaryResponse
open ReproductiveSpecificationSymmetry ProducedPrimitivePresentationTransport
open ActualBoundaryJetDescent ActualPrimitiveContraction ActualGeneratorSector
open SpecifiedPresentationPrimitive

example {compact : Bool} {Index : Type*} {s : State compact Index}
    {y : Kernel × State compact (Option Index)} (h : Specification (enrich s) y) :
    (y.2.content none : Section) =
        kernelSection compact 3 ((1 / 2 : ℂ) • producedAnchor s) ∧
      (∀ v, outputJet y v = markerJet compact (producedAnchor s) v) := by
  refine ⟨marker_of_specification h, ?_⟩
  intro v
  rw [jet_of_specification h, actualJet_eq]

example {compact : Bool} {Index : Type*} {s : State compact Index}
    {y : Kernel × State compact (Option Index)} (h : Specification (enrich s) y) :
    primitiveReadout y ≠ 0 ∧ Module.finrank ℝ (lineReadout y) = 1 ∧
      ∀ v, v ∈ ActualBoundaryPhasePlane.actualPlane s ↔
        ∀ w, outputJet y w = 0 → realPairing v w = 0 :=
  rank_and_plane_of_specification h

example {compact : Bool} {Index : Type*} {s : State compact Index}
    {y : Kernel × State compact (Option Index)} (h : Specification (enrich s) y)
    (U : Vec ≃ₗ[ℝ] Vec)
    (hmetric : ∀ x w, realPairing (U x) (U w) = realPairing x w)
    (hnull : ∀ x, outputJet y (U x) = 0 ↔ outputJet y x = 0)
    (hq : U (markerReadout y) = markerReadout y) {v : Vec}
    (hv : v ∈ lineReadout y) : U v ∈ lineReadout y :=
  line_preserved_of_specified_jet h U hmetric hnull hq hv

section Limits
variable {compact : Bool} {Index I : Type*}
    [TopologicalSpace (Kernel × State compact (Option Index))]
    [T2Space (Kernel × State compact (Option Index))]
    (A : Drk.DRK.Analytic.Presentations (State compact (Option Index))
      (Kernel × State compact (Option Index)) I) (l : Filter I) [NeBot l]

example {s t : State compact Index}
    (p : A.presentation (enrich s)) (q : A.presentation (enrich t))
    (hp : ∀ᶠ j in l, Specification (enrich s) (A.value (enrich s) p j))
    (hq : ∀ᶠ j in l, Specification (enrich t) (A.value (enrich t) q j))
    {y z : Kernel × State compact (Option Index)}
    (hy : A.StableAt l (enrich s) y) (hz : A.StableAt l (enrich t) z)
    (U : Vec ≃ₗ[ℝ] Vec)
    (hmetric : ∀ x w, realPairing (U x) (U w) = realPairing x w)
    (hkernel : ∀ x w, kernel compact 3 (U x) (U w) = kernel compact 3 x w)
    (hanchor : U (producedAnchor s) = producedAnchor t) :
    (∀ v, outputJet z (U v) = outputJet y v) ∧
      U (primitiveReadout y) = primitiveReadout z :=
  transport_of_specifications (specification_of_eventual_presentation A l p hp hy)
    (specification_of_eventual_presentation A l q hq hz) U hmetric hkernel hanchor

example (P : Drk.DRK.ClosureProposal Kernel (State compact (Option Index)))
    (hreal : Drk.DRK.Analytic.Realizes A l P) {s : State compact Index}
    (p : A.presentation (enrich s))
    (hp : ∀ᶠ j in l, Specification (enrich s) (A.value (enrich s) p j))
    {y : Kernel × State compact (Option Index)} (hout : P.action (enrich s) = some y) :
    (y.2.content none : Section) =
        kernelSection compact 3 ((1 / 2 : ℂ) • producedAnchor s) ∧
      (∀ v, outputJet y v = actualJet s v) ∧
      primitiveReadout y = primitiveVector s :=
  readout_of_realized_presentation A l P hreal p hp hout

end Limits

example {compact : Bool} {Index : Type*} {s : State compact Index}
    {y : Kernel × State compact (Option Index)} (h : Specification (enrich s) y)
    (U : {q : Quaternion ℝ // Quaternion.normSq q = 1} → Vec ≃ₗ[ℝ] Vec)
    (hmetric : ∀ g x w, realPairing (U g x) (U g w) = realPairing x w)
    (hnull : ∀ g x, outputJet y (U g x) = 0 ↔ outputJet y x = 0)
    (hq : ∀ g, U g (markerReadout y) = markerReadout y)
    (J : Vec →ₗ[ℝ] (Fin 3 → ℝ)) (hnonzero : J (primitiveReadout y) ≠ 0)
    (hintertwine : ∀ g,
      QuaternionicBoundaryObstruction.unitQuaternionRotations g (J (primitiveReadout y)) =
        J (U g (primitiveReadout y))) : False :=
  no_boundary_identification_of_specified_jet
    QuaternionicBoundaryObstruction.unitQuaternionRotations
    QuaternionicBoundaryObstruction.no_invariant_vertical_line h U hmetric hnull hq
    J hnonzero hintertwine

#print axioms output_eq_actual
#print axioms marker_of_specification
#print axioms markerReadout_of_specification
#print axioms jet_of_specification
#print axioms primitive_of_specification
#print axioms rank_and_plane_of_specification
#print axioms primitive_descends_of_specifications
#print axioms transport_of_specifications
#print axioms no_boundary_identification_of_specification
#print axioms line_preserved_of_specified_jet
#print axioms no_boundary_identification_of_specified_jet
#print axioms specification_of_eventual_presentation
#print axioms readout_of_realized_presentation
