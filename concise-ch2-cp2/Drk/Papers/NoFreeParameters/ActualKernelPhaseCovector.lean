import Drk.Papers.NoFreeParameters.ActualPrimitiveContraction
import Drk.Papers.NoFreeParameters.ActualBoundaryJetDescent
import Drk.Papers.NoFreeParameters.ActualPhaseCharacter
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
The actual scalar contact readout is the phase differential of the literal
produced marker at its regular half-radius probe. The logarithm is evaluated
only near a positive, nonzero INTERIOR section value. No logarithm of the
singular noncompact diagonal kernel at the boundary is used.

Probe variation and label variation have opposite signs for this Hermitian
kernel. Both are calculated below, with the original degree-three kernel and
its scale retained. Exact preservation of this SAME complex scalar kernel by
a real-linear transport preserves the covector. This result supplies no map
from the full quaternionic/octonionic symmetry groups into these transports;
that candidate-to-actual identification remains a separate obligation.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ActualKernelPhaseCovector

open Matrix KernelJetCarrier GlobalReturnSuccessor IntrinsicPhaseSuccessor
open ProducedBoundaryResponse ActualBoundaryScalarReadout ActualBoundaryJetDescent
open ActualPrimitiveContraction ActualPhaseResponseLine

variable {compact : Bool} {Index : Type*}

/-- Phase differential of the section with its probe varied at half radius. -/
-- Review role: SUPPORT | ActualKernelPhaseCovector.markerPhaseCovector
def markerPhaseCovector (compact : Bool) (q v : Vec) : ℝ :=
  (markerJet compact q v / (baseValue compact : ℂ)).im

/-- The covector read from the literal indexed successor section. -/
-- Review role: SUPPORT | ActualKernelPhaseCovector.actualPhaseCovector
def actualPhaseCovector (s : State compact Index) (v : Vec) : ℝ :=
  (actualJet s v / (baseValue compact : ℂ)).im

-- Review role: BRIDGE | ActualKernelPhaseCovector.actualPhaseCovector_eq
theorem actualPhaseCovector_eq (s : State compact Index) (v : Vec) :
    actualPhaseCovector s v = markerPhaseCovector compact (producedAnchor s) v := by
  rw [actualPhaseCovector, actualJet_eq]
  rfl

/-- The exact coefficient includes the sign of probe variation. -/
-- Review role: MAIN | ActualKernelPhaseCovector.phaseCovector_from_primitive
theorem phaseCovector_from_primitive {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (v : Vec) :
    actualPhaseCovector s v =
      (-scalarVelocity compact / (4 * baseValue compact)) * scalarReadout s v := by
  rw [actualPhaseCovector, actualJet_eq,
    markerJet_formula (producedAnchor_normSq hs), scalarReadout_formula hs]
  simp only [Complex.div_ofReal_im, Complex.mul_im, Complex.neg_re,
    Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero, zero_mul, add_zero]
  change -scalarVelocity compact * contact (producedAnchor s) v / baseValue compact = _
  ring

/-- The phase differential detects the actual response with positive weight. -/
-- Review role: MAIN | ActualKernelPhaseCovector.phaseCovector_response
theorem phaseCovector_response {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    actualPhaseCovector s (responseVector s) =
      if compact then (3 / 5 : ℝ) else 1 := by
  rw [phaseCovector_from_primitive hs, scalarReadout_response hs]
  cases compact <;> norm_num [scalarVelocity, baseValue]

-- Review role: BRIDGE | ActualKernelPhaseCovector.phaseCovector_response_nonzero
theorem phaseCovector_response_nonzero {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    actualPhaseCovector s (responseVector s) ≠ 0 := by
  rw [phaseCovector_response hs]
  cases compact <;> norm_num

/-- The logarithmic phase readout has exactly the already calculated scalar nullspace. -/
-- Review role: MAIN | ActualKernelPhaseCovector.phaseCovector_zero_iff_scalarReadout
theorem phaseCovector_zero_iff_scalarReadout {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (v : Vec) :
    actualPhaseCovector s v = 0 ↔ scalarReadout s v = 0 := by
  rw [phaseCovector_from_primitive hs]
  have hc : -scalarVelocity compact / (4 * baseValue compact) ≠ 0 := by
    cases compact <;> norm_num [scalarVelocity, baseValue]
  simp only [mul_eq_zero, hc, false_or]

/-- On the boundary tangent space, that scalar nullspace is the horizontal space. -/
-- Review role: BRIDGE | ActualKernelPhaseCovector.phaseCovector_zero_iff_horizontal
theorem phaseCovector_zero_iff_horizontal {s : State compact Index}
    (hs : GluedAdmitted compact Index s) {v : Vec}
    (hv : SphereTangent (producedAnchor s) v) :
    actualPhaseCovector s v = 0 ↔ Horizontal (producedAnchor s) v := by
  rw [phaseCovector_zero_iff_scalarReadout hs]
  exact scalarReadout_zero_iff_horizontal hs hv

/-- Real-linear transport preserving the same bare kernel transports its phase covector. -/
-- Review role: MAIN | ActualKernelPhaseCovector.markerPhaseCovector_transport
theorem markerPhaseCovector_transport (U : Vec ≃ₗ[ℝ] Vec)
    (hkernel : ∀ z w, kernel compact 3 (U z) (U w) = kernel compact 3 z w)
    (q v : Vec) :
    markerPhaseCovector compact (U q) (U v) = markerPhaseCovector compact q v := by
  simp only [markerPhaseCovector, markerJet_transport U hkernel]

/-- Fixing the produced point pins the actual covector, with multiplier one. -/
-- Review role: MAIN | ActualKernelPhaseCovector.actualPhaseCovector_fixed
theorem actualPhaseCovector_fixed (s : State compact Index) (U : Vec ≃ₗ[ℝ] Vec)
    (hkernel : ∀ z w, kernel compact 3 (U z) (U w) = kernel compact 3 z w)
    (hq : U (producedAnchor s) = producedAnchor s) (v : Vec) :
    actualPhaseCovector s (U v) = actualPhaseCovector s v := by
  simp only [actualPhaseCovector_eq]
  simpa only [hq] using markerPhaseCovector_transport U hkernel (producedAnchor s) v

/-- Consequently the primitive scalar covector is fixed by the same exact transports. -/
-- Review role: MAIN | ActualKernelPhaseCovector.scalarReadout_fixed_of_kernel
theorem scalarReadout_fixed_of_kernel {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (U : Vec ≃ₗ[ℝ] Vec)
    (hkernel : ∀ z w, kernel compact 3 (U z) (U w) = kernel compact 3 z w)
    (hq : U (producedAnchor s) = producedAnchor s) (v : Vec) :
    scalarReadout s (U v) = scalarReadout s v := by
  have h := actualPhaseCovector_fixed s U hkernel hq v
  rw [phaseCovector_from_primitive hs, phaseCovector_from_primitive hs] at h
  have hc : -scalarVelocity compact / (4 * baseValue compact) ≠ 0 := by
    cases compact <;> norm_num [scalarVelocity, baseValue]
  exact mul_left_cancel₀ hc h

/-- The regular section value lies inside the logarithm's analytic branch. -/
-- Review role: BRIDGE | ActualKernelPhaseCovector.variedValue_zero_in_slitPlane
theorem variedValue_zero_in_slitPlane {s : State compact Index}
    (hs : GluedAdmitted compact Index s) : variedValue s 0 ∈ Complex.slitPlane := by
  rw [variedValue_zero hs, Complex.ofReal_mem_slitPlane]
  exact baseValue_positive compact

/-- The actual logarithmic phase derivative along the admitted INPUT phase
curve is calculated, rather than inferred from a boundary logarithm. Its
negative sign reflects varying the conjugate-linear label slot. -/
-- Review role: MAIN | ActualKernelPhaseCovector.varied_log_phase_derivative
theorem varied_log_phase_derivative {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    HasDerivAt (fun t => (Complex.log (variedValue s t)).im)
      (if compact then (-3 / 5 : ℝ) else -1) 0 := by
  have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0
    ((variedValue_hasDerivAt hs).clog_real (variedValue_zero_in_slitPlane hs))
  rw [variedValue_zero hs] at h
  simp only [Complex.imCLM_apply, Complex.div_ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_im, Complex.I_re, mul_one, zero_mul, add_zero] at h
  cases compact <;> norm_num [scalarVelocity, baseValue] at h ⊢ <;> exact h

/-- Every differentiable label curve through the produced boundary point
has this logarithmic phase differential at the fixed INTERIOR probe. This
identifies the primitive scalar readout itself, not only one test velocity. -/
-- Review role: MAIN | ActualKernelPhaseCovector.label_log_phase_derivative
theorem label_log_phase_derivative {s : State compact Index}
    (hs : GluedAdmitted compact Index s) {v : Vec} {curve : ℝ → Vec}
    (hbase : curve 0 = producedAnchor s) (hc : HasDerivAt curve v 0) :
    HasDerivAt (fun t => (Complex.log (kernel compact 3
      ((1 / 2 : ℂ) • producedAnchor s) ((1 / 2 : ℂ) • curve t))).im)
      ((scalarVelocity compact / (4 * baseValue compact)) * scalarReadout s v) 0 := by
  have hb : kernel compact 3 ((1 / 2 : ℂ) • producedAnchor s)
      ((1 / 2 : ℂ) • curve 0) = (baseValue compact : ℂ) := by
    rw [hbase]
    simpa only [variedValue, sectionValue, phase_curve_zero,
      producedMarker_formula hs, halfAnchor, KernelJetCarrier.kernelSection] using
      variedValue_zero hs
  have hz : kernel compact 3 ((1 / 2 : ℂ) • producedAnchor s)
      ((1 / 2 : ℂ) • curve 0) ∈ Complex.slitPlane := by
    rw [hb, Complex.ofReal_mem_slitPlane]
    exact baseValue_positive compact
  have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0
    ((half_marker_curve_derivative (compact := compact)
      (producedAnchor_normSq hs) hbase hc).clog_real hz)
  rw [hb] at h
  simp only [Complex.imCLM_apply] at h
  convert h using 1
  rw [scalarReadout_formula hs]
  have hswap : (overlap (producedAnchor s) v).im =
      -contact (producedAnchor s) v := by
    have he : overlap (producedAnchor s) v = star (overlap v (producedAnchor s)) := by
      simp [overlap, mul_comm]
    rw [he]
    simp [contact]
  simp only [Complex.div_ofReal_im, Complex.mul_im, Complex.neg_re,
    Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero, zero_mul, add_zero, hswap]
  ring

/-- This is the same weight-one input character already acting on the
produced anchor, not a newly selected scalar phase. -/
-- Review role: MAIN | ActualKernelPhaseCovector.phaseCurve_from_character
theorem phaseCurve_from_character {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (t : ℝ) :
    producedAnchor (phaseCurve compact Index s t) =
      ActualPhaseCharacter.character
        (ActualPhaseCharacter.axisEmbedding (ActualPhaseCharacter.realPhase t)) •
          producedAnchor s := by
  rw [ActualPhaseCharacter.character_realPhase]
  exact producedAnchor_phaseCurve hs t

end Drk.FPL.ActualKernelPhaseCovector
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
