import Drk.Papers.NoFreeParameters.ConstructedUniqueness
import Drk.Papers.NoFreeParameters.ActualBoundaryPlaneExtension
import Drk.Papers.NoFreeParameters.Exhaustion

/-!
Connect any rule satisfying the implemented complete specification to the
literal produced marker, its spatial jet and its nonzero primitive variation.
The specification supplier is used before differentiation; no limit or decoder
continuity is assumed. These connections discharge marker/response identities
for this specified family rather than asking for them again.

The primitive real line, its radial/phase real plane and the ambient response
are kept separate. The plane is a complex line after restriction of scalars,
but is not the primitive real line and does not contain the entering horizontal
anchor. Thus this local identification does not discharge future detection or
C7 for an independently supplied admitted response space.
-/

noncomputable section
namespace Drk.FPL.SpecifiedPrimitiveResponse

open GlobalReturnSuccessor IntrinsicPhaseSuccessor KernelJetCarrier
open ReproductiveSpecificationSymmetry ProducedBoundaryResponse ActualPhaseResponseLine
open ActualBoundaryPhasePlane ActualBoundaryJetDescent ActualGeneratorSector
open ActualBoundaryScalarReadout

local instance : ContinuousSMul ℝ ℂ where
  continuous_smul := by
    simpa only [Complex.real_smul] using
      (Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd

variable {compact : Bool} {Index : Type*}

/-- Whole-output uniqueness supplies the direction readout of every specified rule. -/
-- Review role: BRIDGE | SpecifiedPrimitiveResponse.specified_direction
theorem specified_direction
    (F : State compact Index → Kernel × State compact Index)
    (hF : ∀ s, GluedAdmitted compact Index s → Specification s (F s))
    {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    (F s).2.direction = producedAnchor s :=
  congrArg (fun y => y.2.direction) (ConstructedUniqueness.rule_eq_actual F hF hs)

/-- The derivative belongs to the specified output itself, not only the reference rule. -/
-- Review role: MAIN | SpecifiedPrimitiveResponse.specified_phase_derivative
theorem specified_phase_derivative
    (F : State compact Index → Kernel × State compact Index)
    (hF : ∀ s, GluedAdmitted compact Index s → Specification s (F s))
    {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    HasDerivAt (fun t : ℝ => (F (phaseCurve compact Index s t)).2.direction)
      (responseVector s) 0 := by
  have he : (fun t : ℝ => (F (phaseCurve compact Index s t)).2.direction) =
      (fun t : ℝ => producedAnchor (phaseCurve compact Index s t)) := by
    funext t
    exact specified_direction F hF (phase_curve_admitted compact Index hs t)
  rw [he]
  exact response_hasDerivAt hs

/-- Marker enrichment and specification uniqueness identify the literal indexed section. -/
-- Review role: MAIN | SpecifiedPrimitiveResponse.specified_marker
theorem specified_marker
    (F : State compact (Option Index) → Kernel × State compact (Option Index))
    (hF : ∀ s, GluedAdmitted compact (Option Index) s → Specification s (F s))
    {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    ((F (ActualBoundaryMarker.enrich s)).2.content none : Section) =
      kernelSection compact 3 ((1 / 2 : ℂ) • producedAnchor s) := by
  rw [ConstructedUniqueness.rule_eq_actual F hF (ActualBoundaryMarker.admitted hs)]
  exact ActualBoundaryMarker.produced_content s

/-- Spatial differentiation follows equality of produced sections. -/
-- Review role: BRIDGE | SpecifiedPrimitiveResponse.specified_marker_jet
theorem specified_marker_jet
    (F : State compact (Option Index) → Kernel × State compact (Option Index))
    (hF : ∀ s, GluedAdmitted compact (Option Index) s → Specification s (F s))
    {s : State compact Index} (hs : GluedAdmitted compact Index s) (v : Vec) :
    deriv (fun t : ℝ =>
      ((F (ActualBoundaryMarker.enrich s)).2.content none : Section)
        ((1 / 2 : ℂ) • (producedAnchor s + t • v))) 0 = actualJet s v := by
  rw [specified_marker F hF hs, actualJet_eq]
  rfl

private theorem single_span {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (r : V) : Exhaustion.SingleChannel (Submodule.span 𝕜 {r}) := by
  intro x hx y hy hlin
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
  have hx0 : a • r ≠ 0 := by simpa using hlin.ne_zero 0
  have ha : a ≠ 0 := by intro h; exact hx0 (by simp [h])
  exact ((LinearIndependent.pair_iff' hx0).mp hlin) (b / a)
    (by rw [smul_smul, div_mul_cancel₀ _ ha])

/-- C6's primitive single-channel calculation is real, nonzero, and made on the actual layer. -/
-- Review role: MAIN | SpecifiedPrimitiveResponse.primitive_response_certificate
theorem primitive_response_certificate {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    responseVector s ≠ 0 ∧
      Module.finrank ℝ (responseLine s) = 1 ∧
      Exhaustion.SingleChannel (responseLine s) ∧
      responseLine s = BoundaryLeviLayer.generatedLayer (producedAnchor s) := by
  obtain ⟨hne, hrank⟩ := response_nonzero_and_rank_one hs
  exact ⟨hne, hrank, single_span _, actual_line_eq_levi_layer hs⟩

/-- The complex normal line is explicitly distinguished from the real primitive line. -/
-- Review role: SUPPORT | SpecifiedPrimitiveResponse.complexNormal
def complexNormal (s : State compact Index) : Submodule ℂ Vec :=
  Submodule.span ℂ {producedAnchor s}

/-- The real two-plane is precisely the underlying real carrier of that complex line. -/
-- Review role: BRIDGE | SpecifiedPrimitiveResponse.complexNormal_restrictScalars
theorem complexNormal_restrictScalars {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    (complexNormal s).restrictScalars ℝ = actualPlane s := by
  ext v
  change v ∈ Submodule.span ℂ {producedAnchor s} ↔ v ∈ actualPlane s
  rw [actualPlane_eq_phasePlane hs, mem_phasePlane_iff_complex_multiple,
    Submodule.mem_span_singleton]

/-- A complex single channel is valid for the calculated normal carrier. -/
-- Review role: BRIDGE | SpecifiedPrimitiveResponse.complexNormal_singleChannel
theorem complexNormal_singleChannel (s : State compact Index) :
    Exhaustion.SingleChannel (complexNormal s) := single_span _

/-- The entering horizontal anchor is outside the radial/phase carrier even
in the surviving actual construction. This carrier is not the full tangent space. -/
-- Review role: DIAGNOSTIC | SpecifiedPrimitiveResponse.input_anchor_not_in_actualPlane
theorem input_anchor_not_in_actualPlane {s : State compact Index}
    (hs : GluedAdmitted compact Index s) : s.direction ∉ actualPlane s := by
  intro hin
  rw [actualPlane_eq_phasePlane hs] at hin
  have hz := (mem_phasePlane_iff_normal (producedAnchor_normSq hs)).mp hin
    s.direction (actual_input_horizontal hs)
  have hone : realPairing s.direction s.direction = 1 := by
    have h := hs.2.2
    simpa [realPairing, overlap, Complex.normSq_eq_conj_mul_self, mul_comm] using h
  rw [hone] at hz
  norm_num at hz

/-- A nonzero phase plane cannot be the real primitive line: its jet already
identifies it with all of C as a real vector space. -/
-- Review role: DIAGNOSTIC | SpecifiedPrimitiveResponse.actualPlane_ne_responseLine
theorem actualPlane_ne_responseLine {s : State compact Index}
    (hs : GluedAdmitted compact Index s) : actualPlane s ≠ responseLine s := by
  intro he
  have hp : Module.finrank ℝ (actualPlane s) = 2 := by
    exact (ActualBoundaryPlaneExtension.actualJetEquiv hs).finrank_eq.trans
      Complex.finrank_real_complex
  rw [he, (response_nonzero_and_rank_one hs).2] at hp
  norm_num at hp

/-- A curve of complete actual inputs, retaining the same kernel and phase.
The anchor rotates through a horizontal direction; no new proposal is used. -/
-- Review role: SUPPORT | SpecifiedPrimitiveResponse.rotatingState
def rotatingState (compact : Bool) (t : ℝ) : State compact Unit where
  kernelIn := kernel compact 3
  phase := 1
  direction := ![(Real.cos t : ℂ), (Real.sin t : ℂ)]
  content := fun _ => 0

-- Review role: DIAGNOSTIC | SpecifiedPrimitiveResponse.rotatingState_admitted
theorem rotatingState_admitted (compact : Bool) (t : ℝ) :
    GluedAdmitted compact Unit (rotatingState compact t) := by
  refine ⟨rfl, ?_, ?_⟩
  · norm_num [rotatingState]
  · rw [Fin.sum_univ_two]
    change Complex.normSq (Real.cos t : ℂ) + Complex.normSq (Real.sin t : ℂ) = 1
    rw [Complex.normSq_ofReal, Complex.normSq_ofReal]
    nlinarith [Real.sin_sq_add_cos_sq t]

-- Review role: DIAGNOSTIC | SpecifiedPrimitiveResponse.rotatingState_output
theorem rotatingState_output (compact : Bool) (t : ℝ) :
    producedAnchor (rotatingState compact t) = ![(Real.sin t : ℂ), -(Real.cos t : ℂ)] := by
  change (sharedReturn 1 (rotatingState compact t).direction).mulVec
    (rotatingState compact t).direction = _
  rw [own_direction (rotatingState_admitted compact t).2.2]
  ext i
  fin_cases i <;> simp only [CarriedAnchorFrame.companion, rotatingState,
    Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
    Complex.star_def, Complex.conj_ofReal] <;> simp

/-- An actual admitted output variation can leave the phase plane. It is
horizontal anchor motion, not the primitive phase variation. -/
-- Review role: DIAGNOSTIC | SpecifiedPrimitiveResponse.rotatingState_derivative
theorem rotatingState_derivative (compact : Bool) :
    HasDerivAt (fun t : ℝ => producedAnchor (rotatingState compact t))
      (![1, 0] : Vec) 0 := by
  have he : (fun t : ℝ => producedAnchor (rotatingState compact t)) =
      (fun t : ℝ => ![(Real.sin t : ℂ), -(Real.cos t : ℂ)]) := by
    funext t
    exact rotatingState_output compact t
  rw [he]
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa using (Real.hasDerivAt_sin 0).ofReal_comp
  · simpa using (Real.hasDerivAt_cos 0).ofReal_comp.neg

-- Review role: DIAGNOSTIC | SpecifiedPrimitiveResponse.rotatingState_velocity_outside_plane
theorem rotatingState_velocity_outside_plane (compact : Bool) :
    (![1, 0] : Vec) ∉ actualPlane (rotatingState compact 0) := by
  simpa [rotatingState] using
    input_anchor_not_in_actualPlane (rotatingState_admitted compact 0)

/-- Every point of that same curve has exact return at every later event.
Thus off-plane whole-anchor motion is not automatically a future kernel defect. -/
-- Review role: DIAGNOSTIC | SpecifiedPrimitiveResponse.rotatingState_recursive_return
theorem rotatingState_recursive_return (compact : Bool) (t : ℝ) (n : ℕ) :
    (gluedProposal compact Unit).action
      (((gluedProposal compact Unit).successor^[n]) (rotatingState compact t)) =
        some (kernel compact 3,
          ((gluedProposal compact Unit).successor^[n + 1]) (rotatingState compact t)) :=
  DRK.RecursiveResponse.orbit_output (gluedProposal compact Unit)
    (gluedDomain compact Unit) (glued_branch compact Unit)
    (rotatingState_admitted compact t) n

end Drk.FPL.SpecifiedPrimitiveResponse
