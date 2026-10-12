import Drk.Papers.NoFreeParameters.ProducedPrimitiveIsotropyObstruction

open Drk.FPL ProducedPrimitiveIsotropyObstruction ProducedPrimitivePresentationTransport
open ActualPrimitiveContraction GlobalReturnSuccessor IntrinsicPhaseSuccessor KernelJetCarrier
open ActualGeneratorSector ProducedBoundaryResponse GeneratedSectionPresentations ActualBoundaryMarker
open Filter Topology

example {compact : Bool} {Index G V : Type*} [AddCommGroup V] [Module ℝ V]
    (rho : G → V ≃ₗ[ℝ] V) (hno : ¬ BoundaryInvariantLine.HasInvariantLine rho)
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    (U : G → Vec ≃ₗ[ℝ] Vec)
    (hmetric : ∀ g x z, realPairing (U g x) (U g z) = realPairing x z)
    (hkernel : ∀ g x z, kernel compact 3 (U g x) (U g z) = kernel compact 3 x z)
    (hq : ∀ g, U g (producedAnchor s) = producedAnchor s)
    (J : Vec →ₗ[ℝ] V) (hnonzero : J (primitiveVector s) ≠ 0)
    (hintertwine : ∀ g, rho g (J (primitiveVector s)) = J (U g (primitiveVector s))) :
    False := no_primitive_identification rho hno hs U hmetric hkernel hq J hnonzero hintertwine

section Limits
variable {compact : Bool} {Index : Type*}
    [TopologicalSpace (Kernel × State compact (Option Index))]
    [T2Space (Kernel × State compact (Option Index))]

-- The hypothetical action is tied to the SAME actual presentation family.
example (P : Drk.DRK.ClosureProposal Kernel (State compact (Option Index)))
    (hreal : Drk.DRK.Analytic.Realizes (presentations compact (Option Index)) atTop P)
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    (U : {q : Quaternion ℝ // Quaternion.normSq q = 1} → Vec ≃ₗ[ℝ] Vec)
    (hmetric : ∀ g x z, realPairing (U g x) (U g z) = realPairing x z)
    (hkernel : ∀ g x z, kernel compact 3 (U g x) (U g z) = kernel compact 3 x z)
    (hq : ∀ g, U g (producedAnchor s) = producedAnchor s)
    {y : Kernel × State compact (Option Index)} (hout : P.action (enrich s) = some y)
    (J : Vec →ₗ[ℝ] (Fin 3 → ℝ)) (hnonzero : J (primitiveReadout y) ≠ 0)
    (hintertwine : ∀ g,
      QuaternionicBoundaryObstruction.unitQuaternionRotations g (J (primitiveReadout y)) =
        J (U g (primitiveReadout y))) : False :=
  quaternionic_identification_excluded_of_limit hs U hmetric hkernel hq
    ((hreal (enrich s) y).mp hout) J hnonzero hintertwine

example {s : State compact Index} (hs : GluedAdmitted compact Index s)
    (U : Bool → Vec ≃ₗ[ℝ] Vec)
    (hmetric : ∀ g x z, realPairing (U g x) (U g z) = realPairing x z)
    (hkernel : ∀ g x z, kernel compact 3 (U g x) (U g z) = kernel compact 3 x z)
    (hq : ∀ g, U g (producedAnchor s) = producedAnchor s)
    {y : Kernel × State compact (Option Index)}
    (hlim : (presentations compact (Option Index)).StableAt atTop (enrich s) y)
    (J : Vec →ₗ[ℝ] (Fin 7 → ℝ)) (hnonzero : J (primitiveReadout y) ≠ 0)
    (hintertwine : ∀ g,
      OctonionicBoundaryObstruction.verticalSymmetry g (J (primitiveReadout y)) =
        J (U g (primitiveReadout y))) : False :=
  octonionic_identification_excluded_of_limit hs U hmetric hkernel hq
    hlim J hnonzero hintertwine

-- Only the actual nullspace is preserved; the primitive vector need not be fixed.
example {s : State compact Index} (hs : GluedAdmitted compact Index s)
    (U : Bool → Vec ≃ₗ[ℝ] Vec)
    (hmetric : ∀ g x z, realPairing (U g x) (U g z) = realPairing x z)
    (hnull : ∀ g x, ActualBoundaryJetDescent.actualJet s (U g x) = 0 ↔
      ActualBoundaryJetDescent.actualJet s x = 0)
    (hq : ∀ g, U g (producedAnchor s) = producedAnchor s)
    {y : Kernel × State compact (Option Index)}
    (hlim : (presentations compact (Option Index)).StableAt atTop (enrich s) y)
    (J : Vec →ₗ[ℝ] (Fin 7 → ℝ)) (hnonzero : J (primitiveReadout y) ≠ 0)
    (hintertwine : ∀ g,
      OctonionicBoundaryObstruction.verticalSymmetry g (J (primitiveReadout y)) =
        J (U g (primitiveReadout y))) : False :=
  no_primitive_identification_of_nullspace_limit OctonionicBoundaryObstruction.verticalSymmetry
    OctonionicBoundaryObstruction.no_invariant_line hs U hmetric hnull hq hlim J hnonzero hintertwine

end Limits

#print axioms no_primitive_identification
#print axioms no_primitive_identification_of_limit
#print axioms quaternionic_identification_excluded_of_limit
#print axioms octonionic_identification_excluded_of_limit

#print axioms no_primitive_identification_of_nullspace
#print axioms no_primitive_identification_of_nullspace_limit
