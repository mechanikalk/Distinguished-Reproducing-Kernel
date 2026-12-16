import Drk.Papers.NoFreeParameters.ActualBoundaryMarker
import Drk.Papers.NoFreeParameters.RecursivePhaseReconstruction
import Drk.Papers.NoFreeParameters.ActualPhaseCharacter

/-!
The phase multiplier recovered from literal produced content in the existing
CH2/CP2 construction. A canonical half-anchor marker is added without removing
any indexed content; its enrichment commutes with the same successor and full
transport. The consecutive-event spatial decoder recovers the phase.

Its ratio under every unitary input transport is det U, so multiplicativity is
derived from that produced-content calculation, not imposed on an opaque
phase register. The same readout has a calculated nonzero derivative along the
existing phase variation and persists at every recursive event.

This extends the carried determinant-phase weight in the constructed complex
model. It does not identify it with the output eigenline weight of the
determinant-one relative comparison, or construct a field-neutral character
on quaternionic or octonionic boundary transports.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ProducedPhaseCharacter

open Matrix Filter GlobalReturnSuccessor IntrinsicPhaseSuccessor
open ActualSuccessorCovariance ProducedPhaseReconstruction ActualBoundaryMarker
open RecursivePhaseReconstruction

variable {compact : Bool} {Index : Type*}

/-- Read the phase using only the entering anchor and the actual produced
canonical marker. All previous indexed content is retained by enrichment. -/
-- Review role: SUPPORT | ProducedPhaseCharacter.decodedPhase
def decodedPhase (s : State compact Index) : ℂ :=
  phaseFromProduced s.direction (1 / 2 : ℂ)
    (((gluedProposal compact (Option Index)).successor (enrich s)).content none : Section)

/-- The exact produced-section reconstruction supplies the phase identity. -/
-- Review role: MAIN | ProducedPhaseCharacter.decodedPhase_eq
theorem decodedPhase_eq {s : State compact Index}
    (hs : GluedAdmitted compact Index s) : decodedPhase s = s.phase := by
  exact actual_phase_from_produced compact (Option Index) (admitted hs) none
    (by norm_num : (1 / 2 : ℂ) ≠ 0) rfl

/-- Nonvanishing comes from the admitted frame and the actual decoded value. -/
-- Review role: BRIDGE | ProducedPhaseCharacter.decodedPhase_nonzero
theorem decodedPhase_nonzero {s : State compact Index}
    (hs : GluedAdmitted compact Index s) : decodedPhase s ≠ 0 := by
  rw [decodedPhase_eq hs]
  intro hz
  have h := hs.2.1
  rw [hz, norm_zero] at h
  exact zero_ne_one h

/-- Every unitary transports the full input before the same produced-section
decoder is evaluated. Its multiplier is calculated to be det U. -/
-- Review role: MAIN | ProducedPhaseCharacter.decodedPhase_transport
theorem decodedPhase_transport (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    decodedPhase (transportState compact Index U s) = U.det * decodedPhase s := by
  rw [decodedPhase_eq (transportState_admitted compact Index U hU hs), decodedPhase_eq hs]
  rfl

/-- The multiplier is a ratio of two actual consecutive-event readouts. -/
-- Review role: SUPPORT | ProducedPhaseCharacter.multiplier
def multiplier (s : State compact Index) (U : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  decodedPhase (transportState compact Index U s) / decodedPhase s

/-- The ratio is independent of the state, including every extra content slot. -/
-- Review role: MAIN | ProducedPhaseCharacter.multiplier_eq_det
theorem multiplier_eq_det (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) {s : State compact Index}
    (hs : GluedAdmitted compact Index s) : multiplier s U = U.det := by
  rw [multiplier, decodedPhase_transport U hU hs]
  exact mul_div_cancel_right₀ _ (decodedPhase_nonzero hs)

/-- Identity transport has unit decoded multiplier. -/
-- Review role: BRIDGE | ProducedPhaseCharacter.multiplier_one
theorem multiplier_one {s : State compact Index}
    (hs : GluedAdmitted compact Index s) : multiplier s 1 = 1 := by
  rw [multiplier_eq_det 1 (by simp) hs, Matrix.det_one]

/-- Composition gives the character law for the actual readout ratios. -/
-- Review role: MAIN | ProducedPhaseCharacter.multiplier_mul
theorem multiplier_mul (U V : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) (hV : V.conjTranspose * V = 1)
    {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    multiplier s (U * V) = multiplier s U * multiplier s V := by
  have hUV : (U * V).conjTranspose * (U * V) = 1 := by
    rw [conjTranspose_mul]
    calc
      V.conjTranspose * U.conjTranspose * (U * V) =
          V.conjTranspose * (U.conjTranspose * U) * V := by noncomm_ring
      _ = 1 := by rw [hU, mul_one, hV]
  rw [multiplier_eq_det (U * V) hUV hs, multiplier_eq_det U hU hs,
    multiplier_eq_det V hV hs, Matrix.det_mul]

/-- No alternative scalar multiplier can agree with the same nonzero decoded
content while differing from the calculated determinant character. -/
-- Review role: MAIN | ProducedPhaseCharacter.multiplier_unique
theorem multiplier_unique (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) {s : State compact Index}
    (hs : GluedAdmitted compact Index s) {c : ℂ}
    (hc : decodedPhase (transportState compact Index U s) = c * decodedPhase s) :
    c = U.det := by
  apply mul_right_cancel₀ (decodedPhase_nonzero hs)
  exact hc.symm.trans (decodedPhase_transport U hU hs)

/-- The same actual readout is reconstructed at every event. -/
-- Review role: MAIN | ProducedPhaseCharacter.decodedPhase_iterate
theorem decodedPhase_iterate {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (m : ℕ) :
    decodedPhase (((gluedProposal compact Index).successor^[m]) s) = decodedPhase s := by
  have hm := DRK.RecursiveResponse.orbit_admitted (gluedProposal compact Index)
    (gluedDomain compact Index) (glued_branch compact Index) hs m
  change GluedAdmitted compact Index (((gluedProposal compact Index).successor^[m]) s) at hm
  rw [decodedPhase_eq hm, decodedPhase_eq hs]
  exact carried_phase_at_each_event compact Index s m

/-- Full input transport and actual recursion give the same character at
every event, without dropping any carried section. -/
-- Review role: BRIDGE | ProducedPhaseCharacter.decodedPhase_transported_iterate
theorem decodedPhase_transported_iterate (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (m : ℕ) :
    decodedPhase (((gluedProposal compact Index).successor^[m])
      (transportState compact Index U s)) = U.det * decodedPhase s := by
  rw [decodedPhase_iterate (transportState_admitted compact Index U hU hs),
    decodedPhase_transport U hU hs]

/-- This phase curve is the existing variation of the complete state's
determinant field, with every indexed section retained. -/
-- Review role: MAIN | ProducedPhaseCharacter.decodedPhase_phaseCurve
theorem decodedPhase_phaseCurve {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (t : ℝ) :
    decodedPhase (phaseCurve compact Index s t) =
      Complex.exp ((t : ℂ) * Complex.I) * decodedPhase s := by
  rw [decodedPhase_eq (phase_curve_admitted compact Index hs t), decodedPhase_eq hs]
  rfl

/-- Differentiate the already calculated produced-content identity. No
derivative is passed through an unspecified topological limit. -/
-- Review role: MAIN | ProducedPhaseCharacter.decodedPhase_derivative
theorem decodedPhase_derivative {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    HasDerivAt (fun t : ℝ => decodedPhase (phaseCurve compact Index s t))
      (Complex.I * decodedPhase s) 0 := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using Complex.ofRealCLM.hasDerivAt
  have he := ((h.mul_const Complex.I).cexp).mul_const (decodedPhase s)
  convert he using 1
  · funext t
    exact decodedPhase_phaseCurve hs t
  · simp

/-- The nonzero character velocity is supplied by the same admitted event. -/
-- Review role: MAIN | ProducedPhaseCharacter.decodedPhase_derivative_nonzero
theorem decodedPhase_derivative_nonzero {s : State compact Index}
    (hs : GluedAdmitted compact Index s) : Complex.I * decodedPhase s ≠ 0 :=
  mul_ne_zero Complex.I_ne_zero (decodedPhase_nonzero hs)

/-- Reproductive return preserves the reconstructed phase while its own
matrix determinant is one. This is distinct from varying the input phase. -/
-- Review role: BRIDGE | ProducedPhaseCharacter.return_and_frame_determinants
theorem return_and_frame_determinants {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    decodedPhase ((gluedProposal compact Index).successor s) = decodedPhase s ∧
      (stateGenerator s).det = 1 := by
  exact ⟨decodedPhase_iterate hs 1,
    sharedReturn_det_one s.phase s.direction hs.2.1 hs.2.2⟩

/-- The group character is exactly the ratio extracted from produced content. -/
-- Review role: MAIN | ProducedPhaseCharacter.character_from_produced
theorem character_from_produced (U : ActualPhaseCharacter.TransportGroup)
    {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    multiplier s U = ActualPhaseCharacter.character U :=
  multiplier_eq_det U U.property.1 hs

/-- Agreement with actual reconstructed phases determines the full complex
input-group character uniquely, without a separately chosen character weight. -/
-- Review role: MAIN | ProducedPhaseCharacter.character_unique
theorem character_unique (χ : ActualPhaseCharacter.TransportGroup →* ℂ)
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    (hχ : ∀ U : ActualPhaseCharacter.TransportGroup,
      decodedPhase (transportState compact Index U s) = χ U * decodedPhase s) :
    χ = ActualPhaseCharacter.character := by
  apply MonoidHom.ext
  intro U
  exact multiplier_unique U U.property.1 hs (hχ U)

/-- Any proposal realizing these same generated presentations has exactly
the decoded phase of their actual successor. This is not identification of
arbitrary presentation families. -/
-- Review role: BRIDGE | ProducedPhaseCharacter.realized_decoded_phase
theorem realized_decoded_phase
    [TopologicalSpace (Kernel × State compact (Option Index))]
    [T2Space (Kernel × State compact (Option Index))]
    (P : DRK.ClosureProposal Kernel (State compact (Option Index)))
    (hreal : DRK.Analytic.Realizes
      (GeneratedSectionPresentations.presentations compact (Option Index)) atTop P)
    {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    phaseFromProduced s.direction (1 / 2 : ℂ)
      ((P.successor (enrich s)).content none : Section) = decodedPhase s := by
  rw [decodedPhase_eq hs]
  have h := same_presentations_reconstruct_at_each_event compact (Option Index) P hreal
    (admitted hs) none (by norm_num : (1 / 2 : ℂ) ≠ 0) rfl 0
  exact h.2.1

/-- The same realized produced content supplies the determinant character
under complete unitary input transport. -/
-- Review role: MAIN | ProducedPhaseCharacter.realized_decoded_phase_transport
theorem realized_decoded_phase_transport
    [TopologicalSpace (Kernel × State compact (Option Index))]
    [T2Space (Kernel × State compact (Option Index))]
    (P : DRK.ClosureProposal Kernel (State compact (Option Index)))
    (hreal : DRK.Analytic.Realizes
      (GeneratedSectionPresentations.presentations compact (Option Index)) atTop P)
    (U : ActualPhaseCharacter.TransportGroup)
    {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    phaseFromProduced (transportState compact Index U s).direction (1 / 2 : ℂ)
      ((P.successor (enrich (transportState compact Index U s))).content none : Section) =
        ActualPhaseCharacter.character U * decodedPhase s := by
  rw [realized_decoded_phase P hreal (transportState_admitted compact Index U U.property.1 hs)]
  exact decodedPhase_transport U U.property.1 hs

end Drk.FPL.ProducedPhaseCharacter
