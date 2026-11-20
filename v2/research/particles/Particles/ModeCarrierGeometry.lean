import Particles.ModeTransport
import Drk.Papers.NoFreeParameters.CompactHomogeneousReturn

/-! Carrier coordinates and all-section transport for the reconstructed mode.
The homogeneous kernel alone has a larger invariance group than the complete
normalized packet. Carrier placement is calculated from the two carried frames. -/
noncomputable section
set_option autoImplicit false
namespace Particles.ModeCarrierGeometry
open Particles.UnitaryTools Particles.ModeReconstruction Particles.ModeTransport Drk.FPL
open Matrix

theorem carrier_embed (B : U FrameIndex) (z : FrameIndex → ℂ) :
    (SharedCarrierFrame.carrier B).val.mulVec (ProjectiveKernelTransport.embed z) =
      ProjectiveKernelTransport.embed (B.val.mulVec z) := by
  funext i
  cases i <;>
    simp [SharedCarrierFrame.carrier, IntrinsicDeterminantLine.carrier,
      ProjectiveKernelTransport.embed, Matrix.fromBlocks_mulVec]

theorem carrier_denominator (B : U FrameIndex) (z : FrameIndex → ℂ) :
    ProjectiveKernelTransport.denominator (SharedCarrierFrame.carrier B).val z = 1 := by
  unfold ProjectiveKernelTransport.denominator
  rw [carrier_embed]
  rfl

theorem carrier_projective (B : U FrameIndex) (z : FrameIndex → ℂ) :
    ProjectiveKernelTransport.projective (SharedCarrierFrame.carrier B).val z = B.val.mulVec z := by
  funext i
  unfold ProjectiveKernelTransport.projective
  rw [carrier_embed, carrier_denominator]
  simp [ProjectiveKernelTransport.embed]

theorem section_multiplier_one (compact : Bool) (B : U FrameIndex) (z : FrameIndex → ℂ) :
    ProjectiveKernelTransport.sectionMultiplier compact 3
      (ProjectiveKernelTransport.denominator (SharedCarrierFrame.carrier B).val z) = 1 := by
  cases compact <;> simp [carrier_denominator, ProjectiveKernelTransport.sectionMultiplier]

/-- Every indexed section is transported by the same actual carrier coordinates. -/
theorem content_transport (compact : Bool) (Index : Type*) (B : U FrameIndex)
    (s : Particles.AdmittedAction.AdmittedState compact Index) (i : Index) (z : FrameIndex → ℂ) :
    ((moveState compact Index B s).val.content i : GlobalReturnSuccessor.Section)
      (ProjectiveKernelTransport.projective (SharedCarrierFrame.carrier B).val z) =
      (s.val.content i : GlobalReturnSuccessor.Section) z := by
  rw [carrier_projective]
  change (s.val.content i : GlobalReturnSuccessor.Section)
    (B.val.conjTranspose.mulVec (B.val.mulVec z)) = _
  rw [mulVec_mulVec, show B.val.conjTranspose * B.val = 1 from B.property.1, one_mulVec]

theorem kernel_transport (compact : Bool) (Index : Type*) (B : U FrameIndex)
    (s : GlobalReturnSuccessor.State compact Index) (z w : FrameIndex → ℂ) :
    (SharedCarrierFrame.act compact Index B s).kernelIn (B.val.mulVec z) (B.val.mulVec w) =
      s.kernelIn z w := by
  change s.kernelIn (B.val.conjTranspose.mulVec (B.val.mulVec z))
    (B.val.conjTranspose.mulVec (B.val.mulVec w)) = _
  rw [mulVec_mulVec, mulVec_mulVec,
    show B.val.conjTranspose * B.val = 1 from B.property.1, one_mulVec, one_mulVec]

theorem positive_form_eq_overlap (x y : CarrierIndex → ℂ) :
    ProjectiveKernelTransport.carrierForm true x y = KernelJetCarrier.overlap x y := by
  simp [ProjectiveKernelTransport.carrierForm, KernelJetCarrier.overlap,
    Fintype.sum_sum_type, add_comm]

def homogeneousKernel (x y : CarrierIndex → ℂ) : ℂ :=
  ProjectiveKernelTransport.carrierForm true x y ^ 3

theorem homogeneous_agrees (Z W : CompactHomogeneousReturn.Homogeneous) :
    homogeneousKernel (CompactHomogeneousReturn.toCarrier Z) (CompactHomogeneousReturn.toCarrier W) =
      CompactHomogeneousReturn.homogeneousKernel Z W := by
  rw [homogeneousKernel, CompactHomogeneousReturn.carrierForm_eq_overlap]
  rfl

/-- All U(3) preserves the homogeneous compact kernel, even though not all
independent carrier/frame pairs preserve reconstruction of the full mode. -/
theorem homogeneous_unitary_invariant (A : U CarrierIndex) (x y : CarrierIndex → ℂ) :
    homogeneousKernel (A.val.mulVec x) (A.val.mulVec y) = homogeneousKernel x y := by
  simp only [homogeneousKernel, positive_form_eq_overlap]
  congr 1
  have h := KernelSectionTransport.overlap_adjoint A.val.conjTranspose x (A.val.mulVec y)
  simpa only [conjTranspose_conjTranspose, mulVec_mulVec,
    show A.val.conjTranspose * A.val = 1 from A.property.1, one_mulVec] using h

/-- The carrier placement is an observable calculated from the two full frames. -/
def placement {compact : Bool} {Index : Type*} (d : Data compact Index) : U CarrierIndex :=
  d.fullFrame * (SharedCarrierFrame.carrier d.frame)⁻¹

theorem placement_reconstruct (compact : Bool) (Index : Type*)
    (s : Particles.AdmittedAction.AdmittedState compact Index) :
    placement (reconstruct compact Index s) = 1 := by
  simp [placement, reconstruct, fullFrame]

/-- The complete placement mismatch is retained under a general component action. -/
theorem placement_split (compact : Bool) (Index : Type*) (p : DeterminantComparison.Pair)
    (d : Data compact Index) :
    placement (split compact Index p d) =
      p.1 * placement d * (SharedCarrierFrame.carrier p.2)⁻¹ := by
  simp [placement, split, mul_assoc]

/-- A carrier placement gives an actual affine chart, including its representative scale. -/
def chart (W : U CarrierIndex) (z : FrameIndex → ℂ) : CarrierIndex → ℂ :=
  W.val.mulVec (ProjectiveKernelTransport.embed z)

theorem homogeneous_chart (W : U CarrierIndex) (z w : FrameIndex → ℂ) :
    homogeneousKernel (chart W z) (chart W w) = KernelJetCarrier.kernel true 3 z w := by
  unfold chart
  rw [homogeneous_unitary_invariant]
  simp [homogeneousKernel, ProjectiveKernelTransport.carrierForm,
    ProjectiveKernelTransport.embed, KernelJetCarrier.kernel]

theorem placed_chart_transport (A W : U CarrierIndex) (B : U FrameIndex) (z : FrameIndex → ℂ) :
    chart (A * W * (SharedCarrierFrame.carrier B)⁻¹) (B.val.mulVec z) =
      A.val.mulVec (chart W z) := by
  unfold chart
  rw [← carrier_embed B z]
  rw [mulVec_mulVec, ← Matrix.UnitaryGroup.mul_val]
  simp only [mul_assoc, inv_mul_cancel, mul_one, Matrix.UnitaryGroup.mul_val, mulVec_mulVec]

end Particles.ModeCarrierGeometry
