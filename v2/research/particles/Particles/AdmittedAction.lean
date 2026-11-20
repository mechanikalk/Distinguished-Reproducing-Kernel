import Particles.SharedCarrierFrame

/-! The shared covariance is an action on the original admitted state domain. -/
noncomputable section
set_option autoImplicit false
namespace Particles.AdmittedAction
open Particles.UnitaryTools Particles.SharedCarrierFrame Drk.FPL

theorem act_admitted (compact : Bool) (Index : Type*) (A : U FrameIndex)
    {s : GlobalReturnSuccessor.State compact Index}
    (hs : IntrinsicPhaseSuccessor.GluedAdmitted compact Index s) :
    IntrinsicPhaseSuccessor.GluedAdmitted compact Index (act compact Index A s) := by
  refine ⟨?_, ?_, ?_⟩
  · funext z w
    change s.kernelIn (A.val.conjTranspose.mulVec z) (A.val.conjTranspose.mulVec w) = _
    rw [hs.1]
    exact KernelSectionTransport.kernel_unitary_invariant compact 3 A.val.conjTranspose
      (by rw [Matrix.conjTranspose_conjTranspose]; exact A.property.2) z w
  · change ‖A.val.det * s.phase‖ = 1
    rw [norm_mul, show ‖A.val.det‖ = 1 from Circle.norm_coe (det FrameIndex A), hs.2.1]
    norm_num
  · change ∑ i, Complex.normSq ((A.val.mulVec s.direction) i) = 1
    rw [KernelSectionTransport.unitary_normSq A.val A.property.1, hs.2.2]

theorem act_admitted_iff (compact : Bool) (Index : Type*) (A : U FrameIndex)
    (s : GlobalReturnSuccessor.State compact Index) :
    IntrinsicPhaseSuccessor.GluedAdmitted compact Index (act compact Index A s) ↔
      IntrinsicPhaseSuccessor.GluedAdmitted compact Index s := by
  refine ⟨fun h => ?_, act_admitted compact Index A⟩
  have hi := act_admitted compact Index A⁻¹ h
  simpa only [← act_mul, inv_mul_cancel, act_one] using hi

abbrev AdmittedState (compact : Bool) (Index : Type*) :=
  {s : GlobalReturnSuccessor.State compact Index //
    IntrinsicPhaseSuccessor.GluedAdmitted compact Index s}

/-- Domain preservation is proved above, rather than included as an action axiom. -/
@[reducible] def admittedAction (compact : Bool) (Index : Type*) :
    MulAction (U FrameIndex) (AdmittedState compact Index) where
  smul A s := ⟨act compact Index A s.val, act_admitted compact Index A s.property⟩
  one_smul s := Subtype.ext (act_one compact Index s.val)
  mul_smul A B s := Subtype.ext (act_mul compact Index A B s.val)

end Particles.AdmittedAction
