import Drk.Papers.NoFreeParameters.QuaternionicDeterminantExtension

/-!
Two complex-unitary label matrices realize the finite quaternionic inversion
relation and preserve both signed canonical scalar kernels. Their determinant
is one, so their action on the actual produced phase has multiplier one, not the
quarter multiplier i required by the actual anchor-fixing phase input.

This calculates the distinction between a kernel-symmetry lift and a lift of
the SAME phase-weighted reproductive input. It is not an H/O realization or
a counterexample to the full reproductive datum. No identification of the
whole RKHS unitary group with the finite label-matrix group is made.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.QuaternionicKernelLiftAudit

open Matrix KernelJetCarrier KernelSectionTransport GlobalReturnSuccessor
  IntrinsicPhaseSuccessor ActualSuccessorCovariance ActualPhaseCharacter
  ProducedPhaseCharacter
open QuaternionicPhaseEmbedding (iCircle iCircle_coe)

/-- The balanced complex quaternionic quarter matrix. -/
-- Review role: SUPPORT | QuaternionicKernelLiftAudit.iTransport
def iTransport : TransportGroup := ⟨!![Complex.I, 0; 0, -Complex.I], by
  constructor <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]⟩

/-- A complex-linear quaternionic j matrix on the full two-coordinate carrier. -/
-- Review role: SUPPORT | QuaternionicKernelLiftAudit.jTransport
def jTransport : TransportGroup := ⟨!![0, 1; -1, 0], by
  constructor <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]⟩

-- Review role: BRIDGE | QuaternionicKernelLiftAudit.iTransport_square
theorem iTransport_square :
    (iTransport : Matrix (Fin 2) (Fin 2) ℂ) * iTransport = -1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [iTransport, Matrix.mul_apply, Fin.sum_univ_two]

-- Review role: BRIDGE | QuaternionicKernelLiftAudit.jTransport_square
theorem jTransport_square :
    (jTransport : Matrix (Fin 2) (Fin 2) ℂ) * jTransport = -1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [jTransport, Matrix.mul_apply, Fin.sum_univ_two]

/-- The finite quaternionic conjugacy relation holds in the same complex
unitary input transport group used by the actual construction. -/
-- Review role: MAIN | QuaternionicKernelLiftAudit.inverting_relation
theorem inverting_relation :
    jTransport * iTransport * jTransport⁻¹ = iTransport⁻¹ := by
  apply Subtype.ext
  change (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) *
      !![Complex.I, 0; 0, -Complex.I] * star !![0, 1; -1, 0] =
        star !![Complex.I, 0; 0, -Complex.I]
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]

-- Review role: BRIDGE | QuaternionicKernelLiftAudit.iTransport_det
theorem iTransport_det :
    (iTransport : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
  norm_num [iTransport, Matrix.det_fin_two]

-- Review role: BRIDGE | QuaternionicKernelLiftAudit.jTransport_det
theorem jTransport_det :
    (jTransport : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
  norm_num [jTransport, Matrix.det_fin_two]

/-- Exact preservation of the same scalar kernels holds for both matrices
and both signs; no absolute value, real part, or kernel rescaling is used. -/
-- Review role: MAIN | QuaternionicKernelLiftAudit.exact_kernel_returns
theorem exact_kernel_returns (compact : Bool) (p : ℕ) (z w : Vec) :
    kernel compact p ((iTransport : Matrix (Fin 2) (Fin 2) ℂ).mulVec z)
        ((iTransport : Matrix (Fin 2) (Fin 2) ℂ).mulVec w) = kernel compact p z w ∧
      kernel compact p ((jTransport : Matrix (Fin 2) (Fin 2) ℂ).mulVec z)
        ((jTransport : Matrix (Fin 2) (Fin 2) ℂ).mulVec w) = kernel compact p z w :=
  ⟨kernel_unitary_invariant compact p (iTransport : Matrix (Fin 2) (Fin 2) ℂ)
      iTransport.property.1 z w,
    kernel_unitary_invariant compact p (jTransport : Matrix (Fin 2) (Fin 2) ℂ)
      jTransport.property.1 z w⟩

/-- In the ACTUAL reproductive construction these two transports preserve
the decoded phase. A kernel lift therefore does not supply its quarter weight. -/
-- Review role: MAIN | QuaternionicKernelLiftAudit.decoded_phase_unchanged
theorem decoded_phase_unchanged {compact : Bool} {Index : Type*}
    {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    decodedPhase (transportState compact Index iTransport s) = decodedPhase s ∧
      decodedPhase (transportState compact Index jTransport s) = decodedPhase s := by
  constructor
  · rw [decodedPhase_transport _ iTransport.property.1 hs, iTransport_det, one_mul]
  · rw [decodedPhase_transport _ jTransport.property.1 hs, jTransport_det, one_mul]

/-- The balanced quaternionic quarter is not the actual weight-one input. -/
-- Review role: DIAGNOSTIC | QuaternionicKernelLiftAudit.iTransport_ne_actual_quarter
theorem iTransport_ne_actual_quarter : iTransport ≠ axisEmbedding iCircle := by
  intro h
  have hd := congrArg character h
  change (iTransport : Matrix (Fin 2) (Fin 2) ℂ).det =
    character (axisEmbedding iCircle) at hd
  rw [iTransport_det, character_axisEmbedding, iCircle_coe] at hd
  have hi := congrArg Complex.im hd
  norm_num at hi

/-- A nonzero actual decoded phase distinguishes the two input actions
directly, without identifying their finite or infinite-dimensional carriers. -/
-- Review role: MAIN | QuaternionicKernelLiftAudit.decoded_phase_differs_from_actual_quarter
theorem decoded_phase_differs_from_actual_quarter {compact : Bool} {Index : Type*}
    {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    decodedPhase (transportState compact Index iTransport s) ≠
      decodedPhase (transportState compact Index (axisEmbedding iCircle) s) := by
  intro hread
  apply QuaternionicDeterminantExtension.no_decoded_quarter_for_inverting_pair
    iTransport jTransport inverting_relation hs
  -- The equality being contradicted turns the actual circle calculation
  -- into the forbidden quarter multiplier for the balanced matrix.
  simpa only [QuaternionicProducedPhaseConnection.decoded_axis_weight iCircle hs,
    iCircle_coe] using hread

end Drk.FPL.QuaternionicKernelLiftAudit
