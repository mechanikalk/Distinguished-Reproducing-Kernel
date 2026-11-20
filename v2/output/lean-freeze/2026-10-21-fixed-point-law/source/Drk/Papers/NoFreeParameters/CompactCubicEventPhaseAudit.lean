import Drk.Papers.NoFreeParameters.CompactCubicEvaluationAdjoint
import Drk.Papers.NoFreeParameters.ProducedPhaseFactorization
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
A calculated real reflection in the SAME complete compact cubic section
metric preserves every full real Gram pairing and fixes the origin value
plane pointwise. Nonetheless it does not preserve the fibers of the actual
two-event phase decoder, even on two literal admitted event pairs.

This tests what real generated transport and origin quotient preservation
alone can supply. The reflection is not asserted to preserve the entire
coherent-section family, the reproductive successor, or all required input
symmetries. It is not an H/O candidate or a counterexample to the full datum.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.CompactCubicEventPhaseAudit

open CompactCubicEvaluationAdjoint CompactCubicQuotientMetric
open CompactCubicSections CompactCubicKernelLift
open KernelJetCarrier KernelSectionTransport ProducedPhaseFactorization
open ProducedPhaseReconstruction GlobalReturnSuccessor IntrinsicPhaseSuccessor
open ActualSuccessorCovariance PhaseSectionCalculation
open scoped InnerProductSpace

abbrev Label := Fin 2 → ℂ
abbrev Carrier := EuclideanSpace ℂ (Fin 10)
local instance : InnerProductSpace ℝ Carrier := InnerProductSpace.rclikeToReal ℂ _

-- Review role: SUPPORT | CompactCubicEventPhaseAudit.marker
 def marker (j : Fin 5) : Label :=
  ![![(1/2:ℂ),0], ![-(1/2:ℂ),0], ![0,-(1/2:ℂ)],
    ![Complex.I/2,0], ![0,Complex.I/2]] j

@[simp] private theorem marker0 : marker 0 = ![(1/2:ℂ),0] := rfl
@[simp] private theorem marker1 : marker 1 = ![-(1/2:ℂ),0] := rfl
@[simp] private theorem marker2 : marker 2 = ![0,-(1/2:ℂ)] := rfl
@[simp] private theorem marker3 : marker 3 = ![Complex.I/2,0] := rfl
@[simp] private theorem marker4 : marker 4 = ![0,Complex.I/2] := rfl

-- Review role: SUPPORT | CompactCubicEventPhaseAudit.difference
 def difference : Carrier := kernelFeature (marker 0) - kernelFeature (marker 1)

/-- Orthogonal reflection in a REAL hyperplane of the original feature metric. -/
-- Review role: SUPPORT | CompactCubicEventPhaseAudit.reflection
 def reflection : Carrier ≃ₗᵢ[ℝ] Carrier :=
  (Submodule.span ℝ {difference})ᗮ.reflection

private theorem complex_gram (z w : Label) :
    inner ℂ (kernelFeature z) (kernelFeature w) = kernel true 3 z w :=
  feature_kernel_gram z w

private theorem real_gram (z w : Label) :
    inner ℝ (kernelFeature z) (kernelFeature w) = (kernel true 3 z w).re := by
  change (inner ℂ (feature (kernelCoefficients z)) (feature (kernelCoefficients w))).re = _
  rw [feature_kernel_gram]

private theorem pair_norms : ‖kernelFeature (marker 0)‖ = ‖kernelFeature (marker 1)‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, real_gram, real_gram]
  norm_num [kernel, overlap, Fin.sum_univ_two, Complex.star_def, map_ofNat]

/-- The reflecting direction is nonzero by its calculated actual kernel norm. -/
-- Review role: MAIN | CompactCubicEventPhaseAudit.difference_norm_sq
 theorem difference_norm_sq : ‖difference‖ ^ 2 = (49/16:ℝ) := by
  rw [difference, norm_sub_sq_real, norm_sq_eq_re_inner (𝕜 := ℝ),
    norm_sq_eq_re_inner (𝕜 := ℝ), real_gram, real_gram, real_gram]
  norm_num [kernel, overlap, Fin.sum_univ_two, Complex.star_def, map_ofNat]

private theorem fixed_of_inner {v : Carrier} (h : inner ℝ difference v = 0) :
    reflection v = v := by
  apply Submodule.reflection_mem_subspace_eq_self
  exact (Submodule.mem_orthogonal_singleton_iff_inner_left).mpr (by simpa only [real_inner_comm] using h)

/-- All five involved marker images are calculated in the full ten-coefficient
Hilbert carrier, with no supplied Gram-preserving transport. -/
-- Review role: MAIN | CompactCubicEventPhaseAudit.reflection_markers
 theorem reflection_markers :
    reflection (kernelFeature (marker 0)) = kernelFeature (marker 1) ∧
    reflection (kernelFeature (marker 1)) = kernelFeature (marker 0) ∧
    reflection (kernelFeature (marker 2)) = kernelFeature (marker 2) ∧
    reflection (kernelFeature (marker 3)) = kernelFeature (marker 3) ∧
    reflection (kernelFeature (marker 4)) = kernelFeature (marker 4) := by
  have hswap : reflection (kernelFeature (marker 0)) = kernelFeature (marker 1) :=
    Submodule.reflection_sub pair_norms
  refine ⟨hswap, ?_, ?_, ?_, ?_⟩
  · have h := congrArg reflection hswap
    simpa only [reflection, Submodule.reflection_reflection] using h.symm
  all_goals
    apply fixed_of_inner
    rw [difference, inner_sub_left, real_gram, real_gram]
    norm_num [kernel, overlap, Fin.sum_univ_two, Complex.star_def, map_ofNat,
      pow_succ, Complex.mul_re, Complex.mul_im, div_eq_mul_inv]

/-- Even the entire actual origin value insertion is fixed, not merely its
range or its real scalar component. -/
-- Review role: MAIN | CompactCubicEventPhaseAudit.origin_fiber_fixed
 theorem origin_fiber_fixed (c : ℂ) : reflection (c • kernelFeature 0) = c • kernelFeature 0 := by
  apply fixed_of_inner
  change (inner ℂ difference (c • kernelFeature 0)).re = 0
  rw [difference, inner_sub_left, inner_smul_right, inner_smul_right]
  rw [complex_gram, complex_gram]
  simp [kernel, overlap]

-- Review role: SUPPORT | CompactCubicEventPhaseAudit.asSection
 def asSection (v : Carrier) : Section := (carrierFeature.symm v : Label → ℂ)

private theorem asSection_kernel (z : Label) : asSection (kernelFeature z) = kernelSection true 3 z := by
  rw [← carrier_kernel, asSection, LinearEquiv.symm_apply_apply]
  rfl

-- Review role: SUPPORT | CompactCubicEventPhaseAudit.pairPhase
 def pairPhase (u v : Carrier) : ℂ := decode (asSection u, asSection v)

private theorem pairPhase_kernel (u v : Label) :
    pairPhase (kernelFeature u) (kernelFeature v) =
      -(columns ((2:ℂ) • u) ((2:ℂ) • v)).det := by
  simp only [pairPhase, decode, asSection_kernel, directionFromSection,
    labelFromSection_kernelSection, phaseFromProduced]
  norm_num

-- Review role: SUPPORT | CompactCubicEventPhaseAudit.baseState
 def baseState : State true Unit := phaseAxisCandidate true Unit 1 (fun _ => (1/2:ℂ))

private def twist : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I,0;0,-Complex.I]
private theorem twist_unitary : twist.conjTranspose * twist = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [twist, Matrix.mul_apply, Fin.sum_univ_two]

-- Review role: SUPPORT | CompactCubicEventPhaseAudit.secondState
 def secondState : State true Unit := transportState true Unit twist baseState

/-- The first tested pair is literally retained and produced content of an
admitted state in the original construction. -/
-- Review role: BRIDGE | CompactCubicEventPhaseAudit.base_event_data
 theorem base_event_data : GluedAdmitted true Unit baseState ∧
    eventData baseState = (asSection (kernelFeature (marker 0)),
      asSection (kernelFeature (marker 2))) := by
  constructor
  · exact phaseAxisCandidate_admitted true Unit 1 (by norm_num) _
  · rw [asSection_kernel, asSection_kernel]
    apply Prod.ext
    · change kernelSection true 3 ((1/2:ℂ) • ![1,0]) = kernelSection true 3 (marker 0)
      apply congrArg (kernelSection true 3)
      ext j
      fin_cases j <;> norm_num
    · change (((gluedProposal true (Option Unit)).successor
        (ActualBoundaryMarker.enrich baseState)).content none : Section) = _
      rw [ActualBoundaryMarker.produced_content]
      have hq : ProducedBoundaryResponse.producedAnchor baseState = ![0, -1] :=
        phaseAxisCandidate_successor_direction true Unit 1 _
      rw [hq]
      apply congrArg (kernelSection true 3)
      ext j
      fin_cases j <;> norm_num


/-- The second tested pair comes from the SAME actual full-state transport,
whose finite input matrix has determinant one. -/
-- Review role: BRIDGE | CompactCubicEventPhaseAudit.second_event_data
 theorem second_event_data : GluedAdmitted true Unit secondState ∧
    eventData secondState = (asSection (kernelFeature (marker 3)),
      asSection (kernelFeature (marker 4))) := by
  refine ⟨transportState_admitted true Unit twist twist_unitary base_event_data.1, ?_⟩
  rw [secondState, eventData_transport twist twist_unitary base_event_data.1,
    base_event_data.2, asSection_kernel, asSection_kernel, asSection_kernel, asSection_kernel,
    Prod.fst, Prod.snd, KernelSectionTransport.pullback_section, KernelSectionTransport.pullback_section]
  apply Prod.ext
  all_goals
    apply congrArg (kernelSection true 3)
    ext j
    fin_cases j <;> norm_num [twist, Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_eq_mul_inv]

/-- Equal actual event phases become unequal under this one computed real
isometry, despite fixed origin insertion and full real Gram preservation. -/
-- Review role: MAIN | CompactCubicEventPhaseAudit.event_phase_fiber_failure
 theorem event_phase_fiber_failure :
    pairPhase (kernelFeature (marker 0)) (kernelFeature (marker 2)) = 1 ∧
    pairPhase (kernelFeature (marker 3)) (kernelFeature (marker 4)) = 1 ∧
    pairPhase (reflection (kernelFeature (marker 0)))
      (reflection (kernelFeature (marker 2))) = -1 ∧
    pairPhase (reflection (kernelFeature (marker 3)))
      (reflection (kernelFeature (marker 4))) = 1 := by
  rw [reflection_markers.1, reflection_markers.2.2.1,
    reflection_markers.2.2.2.1, reflection_markers.2.2.2.2]
  simp only [pairPhase_kernel]
  norm_num [columns, Matrix.det_fin_two, div_eq_mul_inv]
  ring_nf
  norm_num

/-- There is no scalar action through which this real section-pair transport
can factor; the failure is already witnessed by the two admitted event pairs. -/
-- Review role: MAIN | CompactCubicEventPhaseAudit.no_scalar_phase_action
 theorem no_scalar_phase_action : ¬ ∃ a : ℂ → ℂ, ∀ u v : Carrier,
    pairPhase (reflection u) (reflection v) = a (pairPhase u v) := by
  rintro ⟨a, ha⟩
  obtain ⟨h0,h1,h2,h3⟩ := event_phase_fiber_failure
  have e0 := ha (kernelFeature (marker 0)) (kernelFeature (marker 2))
  have e1 := ha (kernelFeature (marker 3)) (kernelFeature (marker 4))
  rw [h0,h2] at e0
  rw [h1,h3] at e1
  norm_num [← e0] at e1

end Drk.FPL.CompactCubicEventPhaseAudit
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
