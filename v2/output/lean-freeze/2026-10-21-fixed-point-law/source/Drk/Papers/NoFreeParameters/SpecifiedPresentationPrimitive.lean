import Drk.Papers.NoFreeParameters.ProducedPrimitivePresentationTransport
import Drk.Papers.NoFreeParameters.ProducedPrimitiveIsotropyObstruction
import Drk.Papers.NoFreeParameters.PrimitiveLineFromBoundaryJet

/-!
Read the literal marker, spatial jet, and primitive contraction from any output
satisfying the SAME full reproductive specification. Presentation algorithms
may differ: one allowed presentation eventually satisfying those equations
suffices to identify any common limit. No continuity of the spatial decoder
or differentiation through a limit is used.

The specification retains its complex two-dimensional companion equations.
Its satisfaction is a substantive construction hypothesis, not a consequence
of Realizes alone. Real covariance retains exact preservation of the same
complex-valued kernel. No H/O primitive-layer identification is asserted.
-/

noncomputable section
namespace Drk.FPL.SpecifiedPresentationPrimitive

open Filter Topology GlobalReturnSuccessor IntrinsicPhaseSuccessor
open KernelJetCarrier GeneratedSectionPresentations ProducedBoundaryResponse
open ActualBoundaryMarker ReproductiveSpecificationSymmetry
open ProducedPrimitivePresentationTransport ActualBoundaryJetDescent
open ActualPrimitiveContraction ActualGeneratorSector

variable {compact : Bool} {Index : Type*}

/-- The probe center and the probed function are both decoded from the output.
The stored direction and phase fields are not read. -/
-- Review role: SUPPORT | SpecifiedPresentationPrimitive.outputJet
def outputJet (y : Kernel × State compact (Option Index)) (v : Vec) : ℂ :=
  deriv (fun t : ℝ => (y.2.content none : Section)
    ((1 / 2 : ℂ) • (markerReadout y + t • v))) 0

/-- The complete specification identifies the whole output before any readout. -/
-- Review role: BRIDGE | SpecifiedPresentationPrimitive.output_eq_actual
theorem output_eq_actual {s : State compact Index}
    {y : Kernel × State compact (Option Index)} (h : Specification (enrich s) y) :
    y = (gluedKernel compact (Option Index) (enrich s),
      (gluedProposal compact (Option Index)).successor (enrich s)) :=
  output_unique h (actual_output_satisfies h.1)

/-- The marker is a literal indexed output section, including for other
rules satisfying the same full specification. -/
-- Review role: MAIN | SpecifiedPresentationPrimitive.marker_of_specification
theorem marker_of_specification {s : State compact Index}
    {y : Kernel × State compact (Option Index)} (h : Specification (enrich s) y) :
    (y.2.content none : Section) =
      kernelSection compact 3 ((1 / 2 : ℂ) • producedAnchor s) := by
  rw [output_eq_actual h]
  exact produced_content s

-- Review role: BRIDGE | SpecifiedPresentationPrimitive.markerReadout_of_specification
theorem markerReadout_of_specification {s : State compact Index}
    {y : Kernel × State compact (Option Index)} (h : Specification (enrich s) y) :
    markerReadout y = producedAnchor s := by
  rw [markerReadout, marker_of_specification h,
    SectionFrameReconstruction.labelFromSection_kernelSection compact 3 (by norm_num),
    smul_smul]
  norm_num

/-- Equality of produced functions identifies their spatial derivatives.
Neither continuity of a decoder nor parametric convergence is needed. -/
-- Review role: MAIN | SpecifiedPresentationPrimitive.jet_of_specification
theorem jet_of_specification {s : State compact Index}
    {y : Kernel × State compact (Option Index)} (h : Specification (enrich s) y)
    (v : Vec) : outputJet y v = actualJet s v := by
  rw [outputJet, marker_of_specification h, markerReadout_of_specification h,
    actualJet_eq]
  rfl

/-- The decoded response is the previously calculated unhalved primitive
contraction, not a newly chosen vector in the phase plane. -/
-- Review role: MAIN | SpecifiedPresentationPrimitive.primitive_of_specification
theorem primitive_of_specification {s : State compact Index}
    {y : Kernel × State compact (Option Index)} (h : Specification (enrich s) y) :
    primitiveReadout y = primitiveVector s := by
  rw [primitiveReadout, markerReadout_of_specification h, primitiveVector_formula (s := s) h.1]

/-- Its nonzero primitive rank and the normal-plane reconstruction come from
the same literal section. The real line and real plane remain distinct. -/
-- Review role: MAIN | SpecifiedPresentationPrimitive.rank_and_plane_of_specification
theorem rank_and_plane_of_specification {s : State compact Index}
    {y : Kernel × State compact (Option Index)} (h : Specification (enrich s) y) :
    primitiveReadout y ≠ 0 ∧ Module.finrank ℝ (lineReadout y) = 1 ∧
      ∀ v, v ∈ ActualBoundaryPhasePlane.actualPlane s ↔
        ∀ w, outputJet y w = 0 → realPairing v w = 0 := by
  have hn : primitiveReadout y ≠ 0 := by
    rw [primitive_of_specification h]
    exact primitiveVector_nonzero (s := s) h.1
  refine ⟨hn, finrank_span_singleton hn, ?_⟩
  intro v
  simp only [jet_of_specification h]
  exact actualPlane_from_jet_nullspace (s := s) h.1 v

/-- Boundary descent is inherited after specification identification, with
all remaining input fields free to differ. -/
-- Review role: MAIN | SpecifiedPresentationPrimitive.primitive_descends_of_specifications
theorem primitive_descends_of_specifications {s t : State compact Index}
    {y z : Kernel × State compact (Option Index)}
    (hy : Specification (enrich s) y) (hz : Specification (enrich t) z)
    (hq : producedAnchor s = producedAnchor t) :
    primitiveReadout y = primitiveReadout z := by
  rw [primitive_of_specification hy, primitive_of_specification hz]
  exact primitiveVector_descends (s := s) (t := t) hy.1 hz.1 hq

/-- Real metric and same-kernel transport simultaneously intertwine the
literal output jet and its identified primitive response. -/
-- Review role: MAIN | SpecifiedPresentationPrimitive.transport_of_specifications
theorem transport_of_specifications {s t : State compact Index}
    {y z : Kernel × State compact (Option Index)}
    (hy : Specification (enrich s) y) (hz : Specification (enrich t) z)
    (U : Vec ≃ₗ[ℝ] Vec)
    (hmetric : ∀ x w, realPairing (U x) (U w) = realPairing x w)
    (hkernel : ∀ x w, kernel compact 3 (U x) (U w) = kernel compact 3 x w)
    (hq : U (producedAnchor s) = producedAnchor t) :
    (∀ v, outputJet z (U v) = outputJet y v) ∧
      U (primitiveReadout y) = primitiveReadout z := by
  constructor
  · intro v
    rw [jet_of_specification hz, jet_of_specification hy]
    exact ActualPrimitiveRealTransport.actualJet_transport_real U hkernel hq v
  · rw [primitive_of_specification hy, primitive_of_specification hz]
    exact ActualPrimitiveRealTransport.primitiveVector_transport_real (s := s) (t := t)
      hy.1 hz.1 U hmetric hkernel hq

/-- After same-specification identification, only a nonzero intertwining
readout of the single primitive vector remains to test a no-line boundary
representation. This theorem does not construct that readout or its transports. -/
-- Review role: MAIN | SpecifiedPresentationPrimitive.no_boundary_identification_of_specification
theorem no_boundary_identification_of_specification
    {G V : Type*} [AddCommGroup V] [Module ℝ V]
    (rho : G → V ≃ₗ[ℝ] V) (hno : ¬ BoundaryInvariantLine.HasInvariantLine rho)
    {s : State compact Index} {y : Kernel × State compact (Option Index)}
    (h : Specification (enrich s) y) (U : G → Vec ≃ₗ[ℝ] Vec)
    (hmetric : ∀ g x w, realPairing (U g x) (U g w) = realPairing x w)
    (hkernel : ∀ g x w, kernel compact 3 (U g x) (U g w) = kernel compact 3 x w)
    (hq : ∀ g, U g (producedAnchor s) = producedAnchor s)
    (J : Vec →ₗ[ℝ] V) (hnonzero : J (primitiveReadout y) ≠ 0)
    (hintertwine : ∀ g, rho g (J (primitiveReadout y)) = J (U g (primitiveReadout y))) :
    False := by
  rw [primitive_of_specification h] at hnonzero hintertwine
  exact ProducedPrimitiveIsotropyObstruction.no_primitive_identification rho hno
    (s := s) h.1 U hmetric hkernel hq J hnonzero hintertwine

/-- The unoriented primitive line is determined by the decoded radial point,
jet nullspace, and real metric of the literal output. Exact complex kernel
preservation is unnecessary for this weaker line-preservation conclusion. -/
-- Review role: MAIN | SpecifiedPresentationPrimitive.line_preserved_of_specified_jet
theorem line_preserved_of_specified_jet {s : State compact Index}
    {y : Kernel × State compact (Option Index)} (h : Specification (enrich s) y)
    (U : Vec ≃ₗ[ℝ] Vec)
    (hmetric : ∀ x w, realPairing (U x) (U w) = realPairing x w)
    (hnull : ∀ x, outputJet y (U x) = 0 ↔ outputJet y x = 0)
    (hq : U (markerReadout y) = markerReadout y)
    {v : Vec} (hv : v ∈ lineReadout y) : U v ∈ lineReadout y := by
  have hn : ∀ x, actualJet s (U x) = 0 ↔ actualJet s x = 0 := by
    simpa only [jet_of_specification h] using hnull
  have ha : U (producedAnchor s) = producedAnchor s := by
    simpa only [markerReadout_of_specification h] using hq
  change v ∈ Submodule.span ℝ {primitiveReadout y} at hv
  change U v ∈ Submodule.span ℝ {primitiveReadout y}
  rw [primitive_of_specification h] at hv ⊢
  exact PrimitiveLineFromBoundaryJet.primitiveLine_preserved_of_jet_nullspace
    (s := s) h.1 U hmetric hn ha hv

/-- Test a candidate primitive identification using only real boundary data
decoded from the specified output. The primitive vector may reverse sign;
the nonzero image still spans a forbidden invariant line. -/
-- Review role: MAIN | SpecifiedPresentationPrimitive.no_boundary_identification_of_specified_jet
theorem no_boundary_identification_of_specified_jet
    {G V : Type*} [AddCommGroup V] [Module ℝ V]
    (rho : G → V ≃ₗ[ℝ] V) (hno : ¬ BoundaryInvariantLine.HasInvariantLine rho)
    {s : State compact Index} {y : Kernel × State compact (Option Index)}
    (h : Specification (enrich s) y) (U : G → Vec ≃ₗ[ℝ] Vec)
    (hmetric : ∀ g x w, realPairing (U g x) (U g w) = realPairing x w)
    (hnull : ∀ g x, outputJet y (U g x) = 0 ↔ outputJet y x = 0)
    (hq : ∀ g, U g (markerReadout y) = markerReadout y)
    (J : Vec →ₗ[ℝ] V) (hnonzero : J (primitiveReadout y) ≠ 0)
    (hintertwine : ∀ g, rho g (J (primitiveReadout y)) = J (U g (primitiveReadout y))) :
    False := by
  apply hno
  apply BoundaryInvariantLine.hasInvariantLine_iff.mpr
  refine ⟨J (primitiveReadout y), hnonzero, ?_⟩
  intro g
  have hv : primitiveReadout y ∈ lineReadout y := Submodule.mem_span_singleton_self _
  have hu := line_preserved_of_specified_jet h (U g) (hmetric g) (hnull g) (hq g) hv
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hu
  rw [hintertwine g]
  apply Submodule.mem_span_singleton.mpr
  exact ⟨a, by simpa only [map_smul] using congrArg J ha⟩

section Presentations

variable {I : Type*} [TopologicalSpace (Kernel × State compact (Option Index))]
    [T2Space (Kernel × State compact (Option Index))]
    (A : DRK.Analytic.Presentations (State compact (Option Index))
      (Kernel × State compact (Option Index)) I) (l : Filter I) [NeBot l]

/-- One allowed presentation eventually solving the full equations suffices
to identify the common limit. No equality of presentation families is assumed.
The eventual specification hypothesis must be calculated for that evaluator. -/
-- Review role: MAIN | SpecifiedPresentationPrimitive.specification_of_eventual_presentation
theorem specification_of_eventual_presentation {s : State compact Index}
    (p : A.presentation (enrich s))
    (hstage : ∀ᶠ j in l, Specification (enrich s) (A.value (enrich s) p j))
    {y : Kernel × State compact (Option Index)}
    (hlim : A.StableAt l (enrich s) y) : Specification (enrich s) y := by
  obtain ⟨j, hj⟩ := hstage.exists
  have hs := hj.1
  let y₀ := (gluedKernel compact (Option Index) (enrich s),
    (gluedProposal compact (Option Index)).successor (enrich s))
  have hconst : A.value (enrich s) p =ᶠ[l] fun _ => y₀ :=
    hstage.mono (fun _ h => output_unique h (actual_output_satisfies hs))
  have ht : Tendsto (A.value (enrich s) p) l (𝓝 y₀) :=
    Filter.Tendsto.congr' hconst.symm tendsto_const_nhds
  have he := tendsto_nhds_unique (hlim p) ht
  rw [he]
  exact actual_output_satisfies hs

/-- An arbitrary proposal realizing that family inherits the exact marker,
jet, and primitive response. Realizes identifies the limit; the stage equations
supply the geometric specification. -/
-- Review role: MAIN | SpecifiedPresentationPrimitive.readout_of_realized_presentation
theorem readout_of_realized_presentation
    (P : DRK.ClosureProposal Kernel (State compact (Option Index)))
    (hreal : DRK.Analytic.Realizes A l P) {s : State compact Index}
    (p : A.presentation (enrich s))
    (hstage : ∀ᶠ j in l, Specification (enrich s) (A.value (enrich s) p j))
    {y : Kernel × State compact (Option Index)} (hout : P.action (enrich s) = some y) :
    (y.2.content none : Section) =
        kernelSection compact 3 ((1 / 2 : ℂ) • producedAnchor s) ∧
      (∀ v, outputJet y v = actualJet s v) ∧
      primitiveReadout y = primitiveVector s := by
  have h := specification_of_eventual_presentation A l p hstage
    ((hreal (enrich s) y).mp hout)
  exact ⟨marker_of_specification h, jet_of_specification h, primitive_of_specification h⟩

end Presentations
end Drk.FPL.SpecifiedPresentationPrimitive
