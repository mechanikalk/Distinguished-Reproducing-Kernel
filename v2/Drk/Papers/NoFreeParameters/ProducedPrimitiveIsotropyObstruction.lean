import Drk.Papers.NoFreeParameters.ProducedPrimitivePresentationTransport
import Drk.Papers.NoFreeParameters.PrimitiveLineFromBoundaryJet
import Drk.Papers.NoFreeParameters.QuaternionicBoundaryObstruction
import Drk.Papers.NoFreeParameters.OctonionicBoundaryObstruction

/-!
An obstruction to identifying the SAME produced primitive readout with a
nonzero vector of a boundary representation having no invariant real line.

The actual vector is first decoded from the literal marker of the fixed
CH2/CP2 presentation family. Its fixedness is calculated from preservation
of the maintained real metric and the SAME complex degree-three kernel,
with the produced boundary point fixed. A proposed real-linear readout into
another primitive carrier need only intertwine on this single actual
vector; no injectivity or intertwining on the entire real four-dimensional
carrier is required. The nullspace variants weaken exact kernel preservation
to preservation of the actual jet nullspace, and only preserve its real line;
orientation reversal is allowed.

The quaternionic and octonionic conclusions rule out such an identification.
They do not construct the missing primitive-carrier map, identify arbitrary
DRK presentations with this family, or show that H/O isotropy preserves this
complex kernel. The whole input may move: only the specified produced
boundary point must be fixed by the tested actual transports.
-/

noncomputable section
namespace Drk.FPL.ProducedPrimitiveIsotropyObstruction

open Filter Topology GlobalReturnSuccessor IntrinsicPhaseSuccessor KernelJetCarrier
open ProducedBoundaryResponse ActualPrimitiveContraction ActualPrimitiveRealTransport
open GeneratedSectionPresentations ActualBoundaryMarker ProducedPrimitivePresentationTransport

variable {compact : Bool} {Index G V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The actual primitive vector cannot admit a nonzero intertwining readout
into a representation with no invariant line. Intertwining is tested only
on that vector, and its fixedness follows from the same-kernel calculation. -/
-- Review role: MAIN | ProducedPrimitiveIsotropyObstruction.no_primitive_identification
theorem no_primitive_identification
    (rho : G → V ≃ₗ[ℝ] V) (hno : ¬ BoundaryInvariantLine.HasInvariantLine rho)
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    (U : G → Vec ≃ₗ[ℝ] Vec)
    (hmetric : ∀ g x z, ActualGeneratorSector.realPairing (U g x) (U g z) =
      ActualGeneratorSector.realPairing x z)
    (hkernel : ∀ g x z, kernel compact 3 (U g x) (U g z) = kernel compact 3 x z)
    (hq : ∀ g, U g (producedAnchor s) = producedAnchor s)
    (J : Vec →ₗ[ℝ] V) (hnonzero : J (primitiveVector s) ≠ 0)
    (hintertwine : ∀ g, rho g (J (primitiveVector s)) = J (U g (primitiveVector s))) :
    False := by
  apply hno
  apply BoundaryInvariantLine.hasInvariantLine_iff.mpr
  refine ⟨J (primitiveVector s), hnonzero, ?_⟩
  intro g
  rw [hintertwine g, primitiveVector_fixed_of_real_boundary hs (U g)
    (hmetric g) (hkernel g) (hq g)]
  exact Submodule.mem_span_singleton_self _

/-- The weaker unoriented-line obstruction needs only the maintained metric,
actual jet nullspace, and radial boundary vector. The primitive vector may
change sign; exact complex-kernel preservation is not a premise. -/
-- Review role: MAIN | ProducedPrimitiveIsotropyObstruction.no_primitive_identification_of_nullspace
theorem no_primitive_identification_of_nullspace
    (rho : G → V ≃ₗ[ℝ] V) (hno : ¬ BoundaryInvariantLine.HasInvariantLine rho)
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    (U : G → Vec ≃ₗ[ℝ] Vec)
    (hmetric : ∀ g x z, ActualGeneratorSector.realPairing (U g x) (U g z) =
      ActualGeneratorSector.realPairing x z)
    (hnull : ∀ g x, ActualBoundaryJetDescent.actualJet s (U g x) = 0 ↔
      ActualBoundaryJetDescent.actualJet s x = 0)
    (hq : ∀ g, U g (producedAnchor s) = producedAnchor s)
    (J : Vec →ₗ[ℝ] V) (hnonzero : J (primitiveVector s) ≠ 0)
    (hintertwine : ∀ g, rho g (J (primitiveVector s)) = J (U g (primitiveVector s))) :
    False := by
  apply hno
  apply BoundaryInvariantLine.hasInvariantLine_iff.mpr
  refine ⟨J (primitiveVector s), hnonzero, ?_⟩
  intro g
  have hv := PrimitiveLineFromBoundaryJet.primitiveLine_preserved_of_jet_nullspace
    hs (U g) (hmetric g) (hnull g) (hq g)
    (Submodule.mem_span_singleton_self (primitiveVector s))
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hv
  apply Submodule.mem_span_singleton.mpr
  refine ⟨a, ?_⟩
  rw [hintertwine g, ← ha, map_smul]

section Limits

variable [TopologicalSpace (Kernel × State compact (Option Index))]
    [T2Space (Kernel × State compact (Option Index))]

/-- The obstruction uses the literal common presentation output: first
identify its section readout, then apply real boundary transport. No spatial
derivative is passed through the limit. -/
-- Review role: MAIN | ProducedPrimitiveIsotropyObstruction.no_primitive_identification_of_limit
theorem no_primitive_identification_of_limit
    (rho : G → V ≃ₗ[ℝ] V) (hno : ¬ BoundaryInvariantLine.HasInvariantLine rho)
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    (U : G → Vec ≃ₗ[ℝ] Vec)
    (hmetric : ∀ g x z, ActualGeneratorSector.realPairing (U g x) (U g z) =
      ActualGeneratorSector.realPairing x z)
    (hkernel : ∀ g x z, kernel compact 3 (U g x) (U g z) = kernel compact 3 x z)
    (hq : ∀ g, U g (producedAnchor s) = producedAnchor s)
    {y : Kernel × State compact (Option Index)}
    (hlim : (presentations compact (Option Index)).StableAt atTop (enrich s) y)
    (J : Vec →ₗ[ℝ] V) (hnonzero : J (primitiveReadout y) ≠ 0)
    (hintertwine : ∀ g, rho g (J (primitiveReadout y)) = J (U g (primitiveReadout y))) :
    False := by
  have he := primitiveReadout_of_limit hs hlim
  rw [he] at hnonzero hintertwine
  exact no_primitive_identification rho hno hs U hmetric hkernel hq J hnonzero hintertwine

/-- Identify the literal marker of the common limit, then use only its
actual jet-nullspace and radial metric data for the line obstruction. -/
-- Review role: MAIN | ProducedPrimitiveIsotropyObstruction.no_primitive_identification_of_nullspace_limit
theorem no_primitive_identification_of_nullspace_limit
    (rho : G → V ≃ₗ[ℝ] V) (hno : ¬ BoundaryInvariantLine.HasInvariantLine rho)
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    (U : G → Vec ≃ₗ[ℝ] Vec)
    (hmetric : ∀ g x z, ActualGeneratorSector.realPairing (U g x) (U g z) =
      ActualGeneratorSector.realPairing x z)
    (hnull : ∀ g x, ActualBoundaryJetDescent.actualJet s (U g x) = 0 ↔
      ActualBoundaryJetDescent.actualJet s x = 0)
    (hq : ∀ g, U g (producedAnchor s) = producedAnchor s)
    {y : Kernel × State compact (Option Index)}
    (hlim : (presentations compact (Option Index)).StableAt atTop (enrich s) y)
    (J : Vec →ₗ[ℝ] V) (hnonzero : J (primitiveReadout y) ≠ 0)
    (hintertwine : ∀ g, rho g (J (primitiveReadout y)) = J (U g (primitiveReadout y))) :
    False := by
  have he := primitiveReadout_of_limit hs hlim
  rw [he] at hnonzero hintertwine
  exact no_primitive_identification_of_nullspace rho hno hs U hmetric hnull hq
    J hnonzero hintertwine

/-- No nonzero real-linear readout of this actual produced marker can
intertwine all quaternionic vertical rotations with the tested same-kernel
boundary symmetries. This rejects the proposed identification, not all
quaternionic reproductive constructions. -/
-- Review role: MAIN | ProducedPrimitiveIsotropyObstruction.quaternionic_identification_excluded_of_limit
theorem quaternionic_identification_excluded_of_limit
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    (U : {q : Quaternion ℝ // Quaternion.normSq q = 1} → Vec ≃ₗ[ℝ] Vec)
    (hmetric : ∀ g x z, ActualGeneratorSector.realPairing (U g x) (U g z) =
      ActualGeneratorSector.realPairing x z)
    (hkernel : ∀ g x z, kernel compact 3 (U g x) (U g z) = kernel compact 3 x z)
    (hq : ∀ g, U g (producedAnchor s) = producedAnchor s)
    {y : Kernel × State compact (Option Index)}
    (hlim : (presentations compact (Option Index)).StableAt atTop (enrich s) y)
    (J : Vec →ₗ[ℝ] (Fin 3 → ℝ)) (hnonzero : J (primitiveReadout y) ≠ 0)
    (hintertwine : ∀ g,
      QuaternionicBoundaryObstruction.unitQuaternionRotations g (J (primitiveReadout y)) =
        J (U g (primitiveReadout y))) : False :=
  no_primitive_identification_of_limit
    QuaternionicBoundaryObstruction.unitQuaternionRotations
    QuaternionicBoundaryObstruction.no_invariant_vertical_line hs U hmetric hkernel hq
    hlim J hnonzero hintertwine

/-- The two calculated octonionic vertical automorphisms already reject a
nonzero identification of the same produced primitive readout satisfying
the displayed transport equations. No octonionic kernel is identified here. -/
-- Review role: MAIN | ProducedPrimitiveIsotropyObstruction.octonionic_identification_excluded_of_limit
theorem octonionic_identification_excluded_of_limit
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    (U : Bool → Vec ≃ₗ[ℝ] Vec)
    (hmetric : ∀ g x z, ActualGeneratorSector.realPairing (U g x) (U g z) =
      ActualGeneratorSector.realPairing x z)
    (hkernel : ∀ g x z, kernel compact 3 (U g x) (U g z) = kernel compact 3 x z)
    (hq : ∀ g, U g (producedAnchor s) = producedAnchor s)
    {y : Kernel × State compact (Option Index)}
    (hlim : (presentations compact (Option Index)).StableAt atTop (enrich s) y)
    (J : Vec →ₗ[ℝ] (Fin 7 → ℝ)) (hnonzero : J (primitiveReadout y) ≠ 0)
    (hintertwine : ∀ g,
      OctonionicBoundaryObstruction.verticalSymmetry g (J (primitiveReadout y)) =
        J (U g (primitiveReadout y))) : False :=
  no_primitive_identification_of_limit OctonionicBoundaryObstruction.verticalSymmetry
    OctonionicBoundaryObstruction.no_invariant_line hs U hmetric hkernel hq
    hlim J hnonzero hintertwine

end Limits
end Drk.FPL.ProducedPrimitiveIsotropyObstruction
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
