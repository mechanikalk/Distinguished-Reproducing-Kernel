import Drk.Papers.NoFreeParameters.PrimitiveLineFromBoundaryJet
import Drk.Papers.NoFreeParameters.ProducedPrimitivePresentationTransport
import Drk.Papers.NoFreeParameters.Exhaustion

/-!
Identify the primitive boundary carrier independently from its response vector.
Its vectors are tangent at the actual produced anchor and orthogonal, for the
maintained real metric, to every zero direction of the actual marker jet.
The existing jet reconstruction and radial orthogonality calculations identify
this geometric carrier with the actual phase-response line and Levi layer.

The equality needs only admission of the actual CH2/CP2 input. Neither carrier
equality nor a rank or channel bound is a hypothesis. At any stable limit of the
same evaluated presentations, it also identifies the decoded primitive line.

This is real primitive-boundary exhaustion. The carrier is defined from the
produced boundary geometry, not by restricting the complete state response to
an assumed channel. It is not the whole successor derivative image, the real
radial/phase plane, or the complex horizontal response. In particular, the
complex-specific `Exhaustion.ResponseData` is not applied to this real line.
-/

noncomputable section
namespace Drk.FPL.ActualPrimitiveCarrierIdentification

open GlobalReturnSuccessor IntrinsicPhaseSuccessor KernelJetCarrier
open ProducedBoundaryResponse ActualPhaseResponseLine ActualGeneratorSector
open ActualBoundaryPhasePlane ActualBoundaryJetDescent ActualPrimitiveContraction
open PrimitiveLineFromBoundaryJet ProducedPrimitivePresentationTransport
open GeneratedSectionPresentations ActualBoundaryMarker Filter Topology

variable {compact : Bool} {Index : Type*}

private theorem pairing_add_left (v w q : Vec) :
    realPairing (v + w) q = realPairing v q + realPairing w q := by
  simp [realPairing, overlap, add_mul, Finset.sum_add_distrib]

private theorem pairing_smul_left (a : ℝ) (v q : Vec) :
    realPairing (a • v) q = a * realPairing v q := by
  simp [realPairing, overlap, Fin.sum_univ_two, Complex.real_smul, Complex.mul_re]
  ring

/-- Tangential metric-normal response of the actual produced marker's jet.
The definition contains neither a response vector nor a chosen absorber. -/
-- Review role: MAIN | ActualPrimitiveCarrierIdentification.boundaryResponse
def boundaryResponse (s : State compact Index) : Submodule ℝ Vec where
  carrier := {v | SphereTangent (producedAnchor s) v ∧
    ∀ w, actualJet s w = 0 → realPairing v w = 0}
  zero_mem' := by simp [SphereTangent, realPairing, overlap]
  add_mem' := by
    intro v w hv hw
    constructor
    · change realPairing (v + w) (producedAnchor s) = 0
      rw [pairing_add_left,
        show realPairing v (producedAnchor s) = 0 from hv.1,
        show realPairing w (producedAnchor s) = 0 from hw.1, add_zero]
    · intro x hx
      rw [pairing_add_left, hv.2 x hx, hw.2 x hx, add_zero]
  smul_mem' := by
    intro a v hv
    constructor
    · change realPairing (a • v) (producedAnchor s) = 0
      rw [pairing_smul_left,
        show realPairing v (producedAnchor s) = 0 from hv.1, mul_zero]
    · intro x hx
      rw [pairing_smul_left, hv.2 x hx, mul_zero]

-- Review role: SUPPORT | ActualPrimitiveCarrierIdentification.mem_boundaryResponse
theorem mem_boundaryResponse (s : State compact Index) (v : Vec) :
    v ∈ boundaryResponse s ↔ SphereTangent (producedAnchor s) v ∧
      ∀ w, actualJet s w = 0 → realPairing v w = 0 := Iff.rfl

/-- The actual jet supplies the normal plane; boundary tangency removes its
radial direction, leaving exactly the calculated primitive contraction. -/
-- Review role: MAIN | ActualPrimitiveCarrierIdentification.boundaryResponse_eq_primitiveSpan
theorem boundaryResponse_eq_primitiveSpan {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    boundaryResponse s = Submodule.span ℝ {primitiveVector s} := by
  ext v
  rw [mem_boundaryResponse, primitive_line_iff_plane_radial_orthogonal hs,
    actualPlane_from_jet_nullspace hs v]
  exact and_comm

/-- The geometric carrier is exhausted by the same actual phase derivative. -/
-- Review role: MAIN | ActualPrimitiveCarrierIdentification.boundaryResponse_eq_responseLine
theorem boundaryResponse_eq_responseLine {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    boundaryResponse s = responseLine s := by
  rw [boundaryResponse_eq_primitiveSpan hs, primitiveVector_eq_response hs,
    Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (by norm_num : (4 : ℝ) ≠ 0))]
  rfl

/-- The independently defined carrier is the bracket-generated Levi layer. -/
-- Review role: MAIN | ActualPrimitiveCarrierIdentification.boundaryResponse_eq_generatedLayer
theorem boundaryResponse_eq_generatedLayer {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    boundaryResponse s = BoundaryLeviLayer.generatedLayer (producedAnchor s) :=
  (boundaryResponse_eq_responseLine hs).trans (actual_line_eq_levi_layer hs)

-- Review role: MAIN | ActualPrimitiveCarrierIdentification.boundaryResponse_rank_one
theorem boundaryResponse_rank_one {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    Module.finrank ℝ (boundaryResponse s) = 1 := by
  rw [boundaryResponse_eq_responseLine hs]
  exact (response_nonzero_and_rank_one hs).2

/-- Single-channel response is a consequence of the calculated geometric
identification, not a premise used to obtain that identification. -/
-- Review role: MAIN | ActualPrimitiveCarrierIdentification.boundaryResponse_singleChannel
theorem boundaryResponse_singleChannel {s : State compact Index}
    (hs : GluedAdmitted compact Index s) : Exhaustion.SingleChannel (boundaryResponse s) := by
  rw [boundaryResponse_eq_primitiveSpan hs]
  intro x hx y hy hlin
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
  have hx0 : a • primitiveVector s ≠ 0 := by simpa using hlin.ne_zero 0
  have ha : a ≠ 0 := by intro h; exact hx0 (by simp [h])
  exact ((LinearIndependent.pair_iff' hx0).mp hlin) (b / a)
    (by rw [smul_smul, div_mul_cancel₀ _ ha])

section Limits

variable [TopologicalSpace (Kernel × State compact (Option Index))]
    [T2Space (Kernel × State compact (Option Index))]

/-- The same evaluated presentation limit supplies the absorber line; no
independent identification of its carrier or continuity of a decoder is assumed. -/
-- Review role: MAIN | ActualPrimitiveCarrierIdentification.boundaryResponse_eq_lineReadout_of_limit
theorem boundaryResponse_eq_lineReadout_of_limit {s : State compact Index}
    (hs : GluedAdmitted compact Index s) {y : Kernel × State compact (Option Index)}
    (hlim : (presentations compact (Option Index)).StableAt atTop (enrich s) y) :
    boundaryResponse s = lineReadout y :=
  (boundaryResponse_eq_generatedLayer hs).trans (lineReadout_of_limit hs hlim).1.symm

/-- Any proposal realizing this same presentation family has the identified
primitive carrier at its actual output. -/
-- Review role: BRIDGE | ActualPrimitiveCarrierIdentification.boundaryResponse_eq_lineReadout_of_output
theorem boundaryResponse_eq_lineReadout_of_output
    (P : DRK.ClosureProposal Kernel (State compact (Option Index)))
    (hreal : DRK.Analytic.Realizes (presentations compact (Option Index)) atTop P)
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    {y : Kernel × State compact (Option Index)} (hout : P.action (enrich s) = some y) :
    boundaryResponse s = lineReadout y :=
  boundaryResponse_eq_lineReadout_of_limit hs ((hreal (enrich s) y).mp hout)

end Limits
end Drk.FPL.ActualPrimitiveCarrierIdentification
