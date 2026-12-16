import NativeSelectedFamily
import NativeJointSignedFamily

/-! Both independently established signed family theorems refer to exactly
the same native predicate. This comparison is downstream of the native proof. -/
noncomputable section
set_option maxHeartbeats 2000000
namespace Concise.NativeSelectedAgreement
open NativeSelectedSource NativeSelectedFamily
open Drk.FPL.IntrinsicPhaseSuccessor

theorem specified_iff (I : Type) (f : NativeJointSigned.Family I) :
    NativeJointSigned.Specified I f ↔ NativeSelectedFamily.Specified I f := Iff.rfl

theorem certificate_iff {I : Type} (f : Geometry.Family I) :
    NativeJointSigned.Specified I (transportFamily f) ↔ Geometry.Certificate I f :=
  transport_specified_iff f

theorem selected_eq (I : Type) :
    NativeJointSigned.selected I = transportFamily (Geometry.solution I).val :=
  NativeSelectedFamily.specified_eq_selected _ (NativeJointSigned.selected_specified I)

theorem successor_eq {face : Bool} {I : Type} (s : Source face I) :
    (NativeJointSigned.successor (nativeInput s)).val =
      toNative ((gluedProposal face I).successor s.val) := by
  have h := congrArg (fun f : NativeJointSigned.Family I => f.2 face (nativeInput s))
    (selected_eq I)
  change (NativeJointSigned.successor (nativeInput s)).val =
    toNative ((gluedProposal face I).successor (originalInput (nativeInput s)).val) at h
  rwa [original_native] at h

theorem dual_eq (k : NativeJointSigned.NKernel) :
    NativeJointSigned.dual k=NativeSelectedFamily.dual k := rfl

end Concise.NativeSelectedAgreement
