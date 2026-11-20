import Particles.UnitaryTools
import Drk.Papers.NoFreeParameters.ActualSuccessorCovariance
import Drk.Papers.NoFreeParameters.IntrinsicDeterminantLine

/-! The carrier and frame action extracted from the existing construction.
The determinant comparison has more automorphisms than this actual action;
no identification of those groups is made. -/
noncomputable section
set_option autoImplicit false
namespace Particles.SharedCarrierFrame
open Matrix Particles.UnitaryTools Drk.FPL

/-- Exactly the existing carrier constructor, with its distinguished line fixed. -/
def carrier : U FrameIndex →* U CarrierIndex where
  toFun A := ⟨IntrinsicDeterminantLine.carrier A.val 1, by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    change (IntrinsicDeterminantLine.carrier A.val 1).conjTranspose *
      IntrinsicDeterminantLine.carrier A.val 1 = 1
    simp [IntrinsicDeterminantLine.carrier, fromBlocks_conjTranspose, fromBlocks_multiply,
      show A.val.conjTranspose * A.val = 1 from A.property.1]⟩
  map_one' := Subtype.ext (by simp [IntrinsicDeterminantLine.carrier, fromBlocks_one])
  map_mul' A B := Subtype.ext (by
    simp [IntrinsicDeterminantLine.carrier, fromBlocks_multiply])

@[simp] theorem carrier_det (A : U FrameIndex) : det CarrierIndex (carrier A) = det FrameIndex A := by
  apply Circle.ext
  change (IntrinsicDeterminantLine.carrier A.val 1).det = A.val.det
  simp [IntrinsicDeterminantLine.carrier]

/-- The actual frame regenerates covariantly, including its determinant phase. -/
theorem frame_covariance (A : U FrameIndex) (δ : ℂ) (u : FrameIndex → ℂ)
    (hu : ∑ i, Complex.normSq (u i) = 1) :
    CarriedAnchorFrame.frame (A.val.det * δ) (A.val.mulVec u) =
      A.val * CarriedAnchorFrame.frame δ u := by
  have hc := ActualSuccessorCovariance.companion_unitary_covariance
    A.val A.property.1 δ u hu
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [CarriedAnchorFrame.frame, hc, Matrix.mul_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]

/-- The phase multiplier is derived from the determinant of the transported frame. -/
theorem frame_det_character (A : U FrameIndex) (δ : ℂ) (u : FrameIndex → ℂ)
    (hu : ∑ i, Complex.normSq (u i) = 1) :
    (CarriedAnchorFrame.frame (A.val.det * δ) (A.val.mulVec u)).det =
      ((det CarrierIndex (carrier A) : Circle) : ℂ) * δ := by
  rw [frame_covariance A δ u hu, Matrix.det_mul, CarriedAnchorFrame.frame_det δ hu,
    carrier_det, coe_det]

abbrev act (compact : Bool) (Index : Type*) (A : U FrameIndex) :=
  ActualSuccessorCovariance.transportState compact Index A.val

theorem act_one (compact : Bool) (Index : Type*)
    (s : GlobalReturnSuccessor.State compact Index) : act compact Index 1 s = s := by
  apply GlobalReturnSuccessor.state_ext
  · funext z w; simp [act, ActualSuccessorCovariance.transportState]
  · simp [act, ActualSuccessorCovariance.transportState]
  · simp [act, ActualSuccessorCovariance.transportState]
  · funext i; apply Subtype.ext; funext z
    change (s.content i : GlobalReturnSuccessor.Section) ((1 : Matrix FrameIndex FrameIndex ℂ).conjTranspose.mulVec z) = _
    simp

theorem act_mul (compact : Bool) (Index : Type*) (A B : U FrameIndex)
    (s : GlobalReturnSuccessor.State compact Index) :
    act compact Index (A * B) s = act compact Index A (act compact Index B s) := by
  apply GlobalReturnSuccessor.state_ext
  · funext z w
    simp [act, ActualSuccessorCovariance.transportState, conjTranspose_mul, mulVec_mulVec]
  · simp [act, ActualSuccessorCovariance.transportState, Matrix.det_mul, mul_assoc]
  · simp [act, ActualSuccessorCovariance.transportState, mulVec_mulVec]
  · funext i; apply Subtype.ext; funext z
    change (s.content i : GlobalReturnSuccessor.Section) ((A.val * B.val).conjTranspose.mulVec z) =
      (s.content i : GlobalReturnSuccessor.Section) (B.val.conjTranspose.mulVec (A.val.conjTranspose.mulVec z))
    rw [conjTranspose_mul, mulVec_mulVec]

/-- Compatibility uses precisely the existing constructor's admitted-state domain. -/
theorem successor_equivariant (compact : Bool) (Index : Type*) (A : U FrameIndex)
    {s : GlobalReturnSuccessor.State compact Index}
    (hs : IntrinsicPhaseSuccessor.GluedAdmitted compact Index s) :
    (IntrinsicPhaseSuccessor.gluedProposal compact Index).successor (act compact Index A s) =
      act compact Index A ((IntrinsicPhaseSuccessor.gluedProposal compact Index).successor s) :=
  ActualSuccessorCovariance.glued_successor_covariance compact Index A.val A.property.1 hs

/-- The dynamically generated return, with exactly its existing valid-frame domain. -/
def returnFrame (δ : ℂ) (u : FrameIndex → ℂ) (hδ : ‖δ‖ = 1)
    (hu : ∑ i, Complex.normSq (u i) = 1) : U FrameIndex :=
  ⟨GlobalReturnSuccessor.sharedReturn δ u,
    Matrix.mem_unitaryGroup_iff'.mpr (GlobalReturnSuccessor.sharedReturn_unitary δ u hδ hu)⟩

theorem returnFrame_det (δ : ℂ) (u : FrameIndex → ℂ) (hδ : ‖δ‖ = 1)
    (hu : ∑ i, Complex.normSq (u i) = 1) : det FrameIndex (returnFrame δ u hδ hu) = 1 := by
  apply Circle.ext
  exact GlobalReturnSuccessor.sharedReturn_det_one δ u hδ hu

theorem returnCarrier_eq_existing (δ : ℂ) (u : FrameIndex → ℂ) (hδ : ‖δ‖ = 1)
    (hu : ∑ i, Complex.normSq (u i) = 1) :
    (carrier (returnFrame δ u hδ hu)).val = GlobalReturnSuccessor.fullCarrier δ u := rfl

end Particles.SharedCarrierFrame
