import Drk.Papers.NoFreeParameters.ActualPrimitiveContraction
import Drk.Papers.NoFreeParameters.ActualBoundaryMarker
import Drk.Papers.NoFreeParameters.ReproductiveSpecificationSymmetry
import Drk.Papers.NoFreeParameters.SectionFrameReconstruction
import Drk.Papers.NoFreeParameters.ActualPrimitiveRealTransport
import Drk.Papers.NoFreeParameters.ActualPresentationOperator

/-!
Identify the primitive readout of the actual finite presentations and their
common limits, using only the literal produced marker section. The marker
label is decoded after the output has been identified; its half-radius is
undone in the label readout, with no rescaling of the section or kernel.
The calculated primitive contraction is four times i times that decoded anchor.

Every indexed input section is retained by enrichment and every allowed
expansion is covered. Limit transport and boundary descent use the SAME
actual presentation family. No continuity of the spatial decoder or
interchange of a derivative and a presentation limit is required.

This is the constructed complex CH2/CP2 family. Its presentation identity is
not asserted for unspecified DRK presentations or for H/O primitive isotropy.
-/

noncomputable section
namespace Drk.FPL.ProducedPrimitivePresentationTransport

open Matrix Filter Topology GlobalReturnSuccessor IntrinsicPhaseSuccessor
open KernelJetCarrier GeneratedSectionPresentations ProducedBoundaryResponse
open ActualSuccessorCovariance ActualBoundaryMarker ActualPrimitiveContraction
open ReproductiveSpecificationSymmetry

variable {compact : Bool} {Index : Type*}

/-- Read the anchor from the literal half-radius marker, not from the stored
direction or determinant field. Only the decoded label is multiplied by two. -/
-- Review role: SUPPORT | ProducedPrimitivePresentationTransport.markerReadout
def markerReadout (y : Kernel × State compact (Option Index)) : Vec :=
  (2 : ℂ) • SectionFrameReconstruction.labelFromSection 3 (y.2.content none : Section)

/-- The coefficient is the unhalved Levi contraction already calculated for
the actual reproductive response; it is not a new normalization. -/
-- Review role: SUPPORT | ProducedPrimitivePresentationTransport.primitiveReadout
def primitiveReadout (y : Kernel × State compact (Option Index)) : Vec :=
  (4 : ℝ) • (Complex.I • markerReadout y)

-- Review role: SUPPORT | ProducedPrimitivePresentationTransport.lineReadout
def lineReadout (y : Kernel × State compact (Option Index)) : Submodule ℝ Vec :=
  Submodule.span ℝ {primitiveReadout y}

/-- Every allowed finite expansion yields the same decoded marker. -/
-- Review role: BRIDGE | ProducedPrimitivePresentationTransport.markerReadout_value
theorem markerReadout_value (s : State compact Index) (p : Presentation (enrich s)) :
    markerReadout (value (enrich s) p) = producedAnchor s := by
  rw [value_eq_actual_output]
  dsimp only [markerReadout]
  rw [produced_content, SectionFrameReconstruction.labelFromSection_kernelSection
    compact 3 (by norm_num), smul_smul]
  norm_num

/-- The evaluated marker supplies exactly the actual primitive response. -/
-- Review role: MAIN | ProducedPrimitivePresentationTransport.primitiveReadout_value
theorem primitiveReadout_value {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (p : Presentation (enrich s)) :
    primitiveReadout (value (enrich s) p) = primitiveVector s := by
  rw [primitiveReadout, markerReadout_value, primitiveVector_formula hs]

/-- Transport is calculated at the finite evaluated stage, for every pair of
allowed expansions, even when the complete input changes. -/
-- Review role: MAIN | ProducedPrimitivePresentationTransport.primitiveReadout_stage_transport
theorem primitiveReadout_stage_transport
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    (p : Presentation (enrich s))
    (q : Presentation (enrich (transportState compact Index U s))) (j : ℕ) :
    primitiveReadout ((presentations compact (Option Index)).value
      (enrich (transportState compact Index U s)) q j) =
    U.mulVec (primitiveReadout ((presentations compact (Option Index)).value (enrich s) p j)) := by
  change primitiveReadout (value _ q) = U.mulVec (primitiveReadout (value _ p))
  rw [primitiveReadout_value (transportState_admitted compact Index U hU hs),
    primitiveReadout_value hs, primitiveVector_transport U hU hs]

section Limits

variable [TopologicalSpace (Kernel × State compact (Option Index))]
    [T2Space (Kernel × State compact (Option Index))]

private theorem limit_eq_actual (s : State compact Index)
    {y : Kernel × State compact (Option Index)}
    (hlim : (presentations compact (Option Index)).StableAt atTop (enrich s) y) :
    y = (gluedKernel compact (Option Index) (enrich s),
      (gluedProposal compact (Option Index)).successor (enrich s)) := by
  have hout := (presentations_realize compact (Option Index) (enrich s) y).mpr hlim
  exact (Option.some.inj hout).symm

/-- Identify the literal produced section first, then decode its spatial
derivative. The decoder need not be continuous in the whole-state topology. -/
-- Review role: MAIN | ProducedPrimitivePresentationTransport.primitiveReadout_of_limit
theorem primitiveReadout_of_limit {s : State compact Index}
    (hs : GluedAdmitted compact Index s) {y : Kernel × State compact (Option Index)}
    (hlim : (presentations compact (Option Index)).StableAt atTop (enrich s) y) :
    primitiveReadout y = primitiveVector s := by
  obtain ⟨p⟩ := (presentations compact (Option Index)).nonempty (enrich s)
  rw [limit_eq_actual s hlim, ← value_eq_actual_output (enrich s) p]
  exact primitiveReadout_value hs p

/-- This is the nonzero primitive line of the actual produced boundary layer. -/
-- Review role: MAIN | ProducedPrimitivePresentationTransport.lineReadout_of_limit
theorem lineReadout_of_limit {s : State compact Index}
    (hs : GluedAdmitted compact Index s) {y : Kernel × State compact (Option Index)}
    (hlim : (presentations compact (Option Index)).StableAt atTop (enrich s) y) :
    lineReadout y = BoundaryLeviLayer.generatedLayer (producedAnchor s) ∧
      Module.finrank ℝ (lineReadout y) = 1 := by
  have he : lineReadout y = Submodule.span ℝ {primitiveVector s} := by
    rw [lineReadout, primitiveReadout_of_limit hs hlim]
  rw [he]
  exact ⟨primitive_span_eq_layer hs, finrank_span_singleton (primitiveVector_nonzero hs)⟩

/-- The two limits inherit the calculated transport, without an assumed
readout covariance law or fixedness of the whole input. -/
-- Review role: MAIN | ProducedPrimitivePresentationTransport.primitiveReadout_transport_of_limits
theorem primitiveReadout_transport_of_limits
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    {y z : Kernel × State compact (Option Index)}
    (hy : (presentations compact (Option Index)).StableAt atTop (enrich s) y)
    (hz : (presentations compact (Option Index)).StableAt atTop
      (enrich (transportState compact Index U s)) z) :
    primitiveReadout z = U.mulVec (primitiveReadout y) := by
  rw [primitiveReadout_of_limit (transportState_admitted compact Index U hU hs) hz,
    primitiveReadout_of_limit hs hy, primitiveVector_transport U hU hs]

/-- Equal produced boundary points determine equal literal-marker primitive
readouts, even when the remaining input and output fields differ. -/
-- Review role: MAIN | ProducedPrimitivePresentationTransport.primitiveReadout_descends_of_limits
theorem primitiveReadout_descends_of_limits {s t : State compact Index}
    (hs : GluedAdmitted compact Index s) (ht : GluedAdmitted compact Index t)
    {y z : Kernel × State compact (Option Index)}
    (hy : (presentations compact (Option Index)).StableAt atTop (enrich s) y)
    (hz : (presentations compact (Option Index)).StableAt atTop (enrich t) z)
    (hq : producedAnchor s = producedAnchor t) : primitiveReadout y = primitiveReadout z := by
  rw [primitiveReadout_of_limit hs hy, primitiveReadout_of_limit ht hz]
  exact primitiveVector_descends hs ht hq

/-- Any proposal realizing this same evaluated family has the calculated
readout at its actual output. The family identification remains explicit. -/
-- Review role: MAIN | ProducedPrimitivePresentationTransport.primitiveReadout_of_realized_output
theorem primitiveReadout_of_realized_output
    (P : DRK.ClosureProposal Kernel (State compact (Option Index)))
    (hreal : DRK.Analytic.Realizes (presentations compact (Option Index)) atTop P)
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    {y : Kernel × State compact (Option Index)} (hout : P.action (enrich s) = some y) :
    primitiveReadout y = primitiveVector s :=
  primitiveReadout_of_limit hs ((hreal (enrich s) y).mp hout)

/-- The presentation-derived primitive readout also intertwines real metric
transports preserving the same bare kernel and the corresponding boundary
points. Complex linearity and complete-input fixedness are not assumptions. -/
-- Review role: MAIN | ProducedPrimitivePresentationTransport.primitiveReadout_transport_real_of_limits
theorem primitiveReadout_transport_real_of_limits {s t : State compact Index}
    (hs : GluedAdmitted compact Index s) (ht : GluedAdmitted compact Index t)
    (U : Vec ≃ₗ[ℝ] Vec)
    (hmetric : ∀ x z, ActualGeneratorSector.realPairing (U x) (U z) =
      ActualGeneratorSector.realPairing x z)
    (hkernel : ∀ x z, kernel compact 3 (U x) (U z) = kernel compact 3 x z)
    (hq : U (producedAnchor s) = producedAnchor t)
    {y z : Kernel × State compact (Option Index)}
    (hy : (presentations compact (Option Index)).StableAt atTop (enrich s) y)
    (hz : (presentations compact (Option Index)).StableAt atTop (enrich t) z) :
    U (primitiveReadout y) = primitiveReadout z := by
  rw [primitiveReadout_of_limit hs hy, primitiveReadout_of_limit ht hz]
  exact ActualPrimitiveRealTransport.primitiveVector_transport_real hs ht U hmetric hkernel hq

/-- Boundary fixedness preserves the rank-one line read from the actual
produced section, even when the complete state is not fixed. -/
-- Review role: MAIN | ProducedPrimitivePresentationTransport.lineReadout_preserved_real_of_limit
theorem lineReadout_preserved_real_of_limit {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (U : Vec ≃ₗ[ℝ] Vec)
    (hmetric : ∀ x z, ActualGeneratorSector.realPairing (U x) (U z) =
      ActualGeneratorSector.realPairing x z)
    (hkernel : ∀ x z, kernel compact 3 (U x) (U z) = kernel compact 3 x z)
    (hq : U (producedAnchor s) = producedAnchor s)
    {y : Kernel × State compact (Option Index)}
    (hy : (presentations compact (Option Index)).StableAt atTop (enrich s) y)
    {v : Vec} (hv : v ∈ lineReadout y) : U v ∈ lineReadout y := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [map_smul, primitiveReadout_transport_real_of_limits hs hs U hmetric hkernel hq hy hy]
  exact Submodule.mem_span_singleton.mpr ⟨a, rfl⟩

/-- The same marker is decoded at every successive event of any proposal
realizing the fixed actual family. All previous indexed content is retained. -/
-- Review role: MAIN | ProducedPrimitivePresentationTransport.recursive_primitiveReadout
theorem recursive_primitiveReadout
    (P : DRK.ClosureProposal Kernel (State compact (Option Index)))
    (hreal : DRK.Analytic.Realizes (presentations compact (Option Index)) atTop P)
    {s : State compact Index} (hs : GluedAdmitted compact Index s) (m : ℕ) :
    primitiveReadout (kernel compact 3, (P.successor^[m + 1]) (enrich s)) =
      primitiveVector (((gluedProposal compact Index).successor^[m]) s) := by
  have hsucc : P.successor = (gluedProposal compact (Option Index)).successor :=
    funext (ActualPresentationOperator.successor_of_generated_limits P hreal)
  rw [hsucc, ← ActualBoundaryMarker.iterate, Function.iterate_succ_apply']
  let t := ((gluedProposal compact Index).successor^[m]) s
  have ht : GluedAdmitted compact Index t :=
    DRK.RecursiveResponse.orbit_admitted (gluedProposal compact Index)
      (gluedDomain compact Index) (glued_branch compact Index) hs m
  obtain ⟨p⟩ := (presentations compact (Option Index)).nonempty (enrich t)
  have he := primitiveReadout_value ht p
  rw [value_eq_actual_output, ← ActualBoundaryMarker.successor] at he
  exact he

end Limits
end Drk.FPL.ProducedPrimitivePresentationTransport
