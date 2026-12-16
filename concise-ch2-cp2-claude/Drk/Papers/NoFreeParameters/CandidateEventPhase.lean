import Drk.Papers.NoFreeParameters.ProducedPhaseFactorization
import Drk.Papers.NoFreeParameters.RealKernelTransportLift
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
Use one real chart identification for both the lifted candidate transport and
the scalar phase reconstructed from consecutive events. The observation
decodes the literal retained and produced marker sections before applying the
chart identification. Its scalar decoder uses the inverse chart and their
signed determinant, with no phase-coordinate readout.

Exact preservation of the same degree-three complex scalar kernel constructs
a unique unitary lift, which transports BOTH observed labels by the candidate
action. A real chart equivalence and the kernel identification remain explicit
prerequisites; they are not inferred for arbitrary H/O candidates from limit
uniqueness. This module calculates their consequences for the actual CH2/CP2
construction, without identifying a vector chart with the whole state space.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.CandidateEventPhase

open Matrix GlobalReturnSuccessor IntrinsicPhaseSuccessor
open ProducedPhaseReconstruction ProducedPhaseCharacter ProducedPhaseFactorization
open ActualBoundaryMarker ActualSuccessorCovariance

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {compact : Bool} {Index : Type*}

/-- The same real chart is applied to labels decoded from both literal
section functions. Extra state content is not claimed to be recoverable. -/
-- Review role: SUPPORT | CandidateEventPhase.observe
def observe (phi : Vec ≃ₗ[ℝ] E) (s : State compact Index) : E × E :=
  (phi (directionFromSection (1 / 2 : ℂ) (eventData s).1),
    phi (directionFromSection (1 / 2 : ℂ) (eventData s).2))

/-- A scalar decoder on candidate label pairs, constructed from the same
inverse chart used to construct their transport lift. -/
-- Review role: SUPPORT | CandidateEventPhase.decode
def decode (phi : Vec ≃ₗ[ℝ] E) (data : E × E) : ℂ :=
  -(columns (phi.symm data.1) (phi.symm data.2)).det

/-- Both coordinates are calculated from the actual retained and produced
sections; they are not separately supplied probe labels. -/
-- Review role: BRIDGE | CandidateEventPhase.observe_eq_anchors
theorem observe_eq_anchors (phi : Vec ≃ₗ[ℝ] E) (s : State compact Index) :
    observe phi s = (phi s.direction, phi (ProducedBoundaryResponse.producedAnchor s)) := by
  unfold observe eventData
  rw [source_marker_direction]
  change (phi s.direction, phi (directionFromSection (1 / 2 : ℂ)
    (((gluedProposal compact (Option Index)).successor (enrich s)).content none : Section))) = _
  rw [produced_content, directionFromSection_kernelSection compact _ (by norm_num)]

/-- The actual phase factors through the candidate event observation. The
observation and decoder are explicit, not an assumed factorization equation. -/
-- Review role: MAIN | CandidateEventPhase.phase_factorization
theorem phase_factorization (phi : Vec ≃ₗ[ℝ] E) (s : State compact Index) :
    decodedPhase s = decode phi (observe phi s) := by
  simpa [decode, observe, ProducedPhaseFactorization.decode, phaseFromProduced] using
    phase_factors_through_events s

/-- The same decoded event pair retains the nonzero actual frame phase. -/
-- Review role: BRIDGE | CandidateEventPhase.decoded_observation_nonzero
theorem decoded_observation_nonzero (phi : Vec ≃ₗ[ℝ] E)
    {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    decode phi (observe phi s) ≠ 0 := by
  rw [← phase_factorization]
  exact decodedPhase_nonzero hs

/-- Construct the unique unitary lift and its simultaneous covariance on
the SAME candidate event observation. The readout and intertwining equations
are consequences of the kernel-preserving candidate action, not premises. -/
-- Review role: MAIN | CandidateEventPhase.exists_unique_lift_with_event_transport
theorem exists_unique_lift_with_event_transport
    (compact : Bool) (Index : Type*) (phi : Vec ≃ₗ[ℝ] E) (K : E → E → ℂ)
    (hchart : ∀ z w, K (phi z) (phi w) = KernelJetCarrier.kernel compact 3 z w)
    (A : E ≃ₗ[ℝ] E) (hK : ∀ x y, K (A x) (A y) = K x y) :
    ∃! M : Matrix (Fin 2) (Fin 2) ℂ,
      M.conjTranspose * M = 1 ∧
      (∀ z, phi (M.mulVec z) = A (phi z)) ∧
      ∀ s : State compact Index, GluedAdmitted compact Index s →
        observe phi (transportState compact Index M s) =
          (A (observe phi s).1, A (observe phi s).2) ∧
        decode phi (A (observe phi s).1, A (observe phi s).2) =
          M.det * decodedPhase s := by
  obtain ⟨M, hM, huniq⟩ := RealKernelTransportLift.exists_unique_unitary_lift
    compact 3 (by decide) phi K hchart A hK
  refine ⟨M, ⟨hM.1, hM.2, ?_⟩, ?_⟩
  · intro s hs
    have hobs : observe phi (transportState compact Index M s) =
        (A (observe phi s).1, A (observe phi s).2) := by
      rw [observe_eq_anchors, observe_eq_anchors,
        ActualBoundaryScalarReadout.producedAnchor_transport M hM.1 hs]
      change (phi (M.mulVec s.direction),
        phi (M.mulVec (ProducedBoundaryResponse.producedAnchor s))) = _
      rw [hM.2, hM.2]
    refine ⟨hobs, ?_⟩
    rw [← hobs, ← phase_factorization]
    exact decodedPhase_transport M hM.1 hs
  · intro N hN
    exact huniq N ⟨hN.1, hN.2.1⟩

end Drk.FPL.CandidateEventPhase

namespace Drk.FPL.CandidateEventPhase

open GlobalReturnSuccessor ProducedPhaseReconstruction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Once the two decoded labels are observed in the same real chart, their
scalar determinant readout is continuous. Finite dimension follows from the
chart equivalence. This does not assert continuity of taking spatial jets
of arbitrary pointwise-convergent section functions. -/
-- Review role: BRIDGE | CandidateEventPhase.decode_continuous
theorem decode_continuous (phi : Vec ≃ₗ[ℝ] E) : Continuous (decode phi) := by
  letI : FiniteDimensional ℝ E := phi.finiteDimensional
  have hc : Continuous (fun x : E => phi.symm x) :=
    phi.symm.toLinearMap.continuous_of_finiteDimensional
  have h0 : Continuous (fun x : E => phi.symm x 0) := (continuous_apply 0).comp hc
  have h1 : Continuous (fun x : E => phi.symm x 1) := (continuous_apply 1).comp hc
  unfold decode
  simp only [columns, Matrix.det_fin_two]
  exact (((h0.comp continuous_fst).mul (h1.comp continuous_snd)).sub
    ((h0.comp continuous_snd).mul (h1.comp continuous_fst))).neg

end Drk.FPL.CandidateEventPhase
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
