import NativeSelectedPhaseAdmission
import Concise.Geometry

/-! The signed kernel family and the whole output rule on all generated,
admitted native inputs are unique for the specified reproductive relation.
The field and the state spaces in this equivalence are fixed constructions. -/
noncomputable section
set_option maxHeartbeats 0
namespace Concise.NativeSelectedFamily
open NativeCauchyScalars (CompletedScalar)
open NativeCauchyComplexEquivalence (readout fromComplex readout_injective readout_fromComplex)
open NativeCompletedPointGeometry (Point pointNeg)
open NativeCompletedComplexGeometry NativeSelectedReturn NativeSelectedSource NativeSelectedCoverage
open NativeSelectedPhaseAdmission
open NativeCompletedDatumBridge (scalarOps)
open Drk.FPL
open Drk.FPL.GlobalReturnSuccessor
open Drk.FPL.IntrinsicPhaseSuccessor
open Drk.FPL.ConstructedDualUniqueness

abbrev NKernel := Point → Point → CompletedScalar
abbrev Input (compact : Bool) (I : Type) := {t : NState I //
  NativeJointGenericSentence.Generated scalarOps compact t ∧
  NativeJointGenericSentence.Admitted scalarOps compact t}
abbrev Source (compact : Bool) (I : Type) := {s : State compact I // GluedAdmitted compact I s}
abbrev Family (I : Type) := (Bool → NKernel) × ((compact : Bool) → Input compact I → NState I)

/-- Both faces are constrained at every generated, admitted input, including
the requirement of a nonzero maintained kernel on each face. -/
def Specified (I : Type) (f : Family I) : Prop :=
  ∀ compact, f.1 compact ≠ (fun _ _ => 0) ∧ ∀ s : Input compact I,
    NativeJointGenericSentence.Relation scalarOps compact s.val (f.1 compact,f.2 compact s)

def nativeInput {compact : Bool} {I : Type} (s : Source compact I) : Input compact I :=
  ⟨toNative s.val,generated s.val,(admitted_iff s.val).mpr s.property⟩

def originalInput {compact : Bool} {I : Type} (t : Input compact I) : Source compact I :=
  ⟨toOriginal t.val t.property.1,(admitted_iff _).mp (by
    rw [toNative_toOriginal]; exact t.property.2)⟩

theorem native_original {compact : Bool} {I : Type} (t : Input compact I) :
    nativeInput (originalInput t) = t := Subtype.ext (toNative_toOriginal t.val t.property.1)

theorem original_native {compact : Bool} {I : Type} (s : Source compact I) :
    originalInput (nativeInput s) = s := Subtype.ext (toOriginal_toNative s.val)

def admittedEquivalence (compact : Bool) (I : Type) : Source compact I ≃ Input compact I where
  toFun := nativeInput
  invFun := originalInput
  left_inv := original_native
  right_inv := native_original

def transportFamily {I : Type} (f : Geometry.Family I) : Family I :=
  (fun compact => toNativeKernel (f.1 compact),
    fun compact t => toNative (f.2 compact (originalInput t)))

theorem transport_event {I : Type} (f : Geometry.Family I) (compact : Bool)
    (s : Source compact I) :
    ((transportFamily f).1 compact,(transportFamily f).2 compact (nativeInput s)) =
      eventReadout (f.1 compact,f.2 compact s) := by
  simp only [transportFamily,original_native,eventReadout]
  rfl

theorem kernel_nonzero_iff (K : Kernel) :
    toNativeKernel K ≠ (fun _ _ => 0) ↔ K ≠ 0 := by
  have hz : toNativeKernel 0 = (fun _ _ => 0) := by
    funext z w
    apply readout_injective
    exact (readout_fromComplex _).trans NativeCauchyComplexEquivalence.readout_zero.symm
  rw [← hz]
  exact (Function.LeftInverse.injective original_kernel_roundtrip).ne_iff

/-- The certificate for the selected original family and the native signed
relation on its transported rule are equivalent. -/
theorem transport_specified_iff {I : Type} (f : Geometry.Family I) :
    Specified I (transportFamily f) ↔ Geometry.Certificate I f := by
  rw [Geometry.certificate_iff_specified]
  constructor
  · intro h compact
    refine ⟨(kernel_nonzero_iff _).mp (h compact).1,?_⟩
    intro s
    have he := (h compact).2 (nativeInput s)
    have ht := congrArg (NativeJointGenericSentence.Relation scalarOps compact (toNative s.val))
      (transport_event f compact s)
    exact (relation_iff_specification s.val (f.1 compact,f.2 compact s)).mp (Eq.mp ht he)
  · intro h compact
    refine ⟨(kernel_nonzero_iff _).mpr (h compact).1,?_⟩
    intro t
    obtain ⟨s,hs⟩ := (admittedEquivalence compact I).surjective t
    change nativeInput s=t at hs
    subst t
    have ht := congrArg (NativeJointGenericSentence.Relation scalarOps compact (toNative s.val))
      (transport_event f compact s)
    exact Eq.mpr ht ((relation_iff_specification s.val (f.1 compact,f.2 compact s)).mpr
      ((h compact).2 s))

def selected (I : Type) : Family I := transportFamily (Geometry.solution I).val

theorem selected_specified (I : Type) : Specified I (selected I) :=
  (transport_specified_iff (Geometry.solution I).val).mpr (Geometry.solution I).property

theorem specified_output {I : Type} (f : Family I) (hf : Specified I f)
    (compact : Bool) (t : Input compact I) :
    (f.1 compact,f.2 compact t) =
      (nativeKernel compact,toNative ((gluedProposal compact I).successor (originalInput t).val)) := by
  apply (relation_iff_successor (originalInput t).val (originalInput t).property _).mp
  have ht : toNative (originalInput t).val = t.val := congrArg Subtype.val (native_original t)
  rw [ht]
  exact (hf compact).2 t

/-- Uniqueness quantifies over every native candidate family. No claim that
the candidate first arose by transport is needed. -/
theorem specified_eq_selected {I : Type} (f : Family I) (hf : Specified I f) :
    f=selected I := by
  have h (compact : Bool) (t : Input compact I) :
      (f.1 compact,f.2 compact t)=((selected I).1 compact,(selected I).2 compact t) :=
    (specified_output f hf compact t).trans
      (specified_output (selected I) (selected_specified I) compact t).symm
  apply Prod.ext
  · funext compact
    obtain ⟨s,hs⟩ := (glued_branch compact I).nonempty
    exact congrArg Prod.fst (h compact (nativeInput ⟨s,hs⟩))
  · funext compact t
    exact congrArg Prod.snd (h compact t)

theorem exists_unique_specified (I : Type) : ∃! f : Family I, Specified I f :=
  ⟨selected I,selected_specified I,specified_eq_selected⟩

theorem specified_kernel {I : Type} (f : Family I) (hf : Specified I f) (compact : Bool) :
    f.1 compact=nativeKernel compact := by
  rw [specified_eq_selected f hf]
  exact toNative_canonical compact

def dual (k : NKernel) : NKernel := fun z w => NativeCauchyScalarInverse.inverse (k z (pointNeg w))

theorem negative_readout (w : Point) : pointReadout (pointNeg w) = -pointReadout w := by
  funext i
  fin_cases i <;> simp [pointReadout,pointNeg,NativeCauchyComplexEquivalence.readout_neg]

theorem dual_transport (K : Kernel) :
    dual (toNativeKernel K) = toNativeKernel (KernelCompactDuality.dual K) := by
  funext z w
  apply readout_injective
  simp only [dual,toNativeKernel,read_inv,readout_fromComplex,negative_readout,
    KernelCompactDuality.dual_apply]

/-- The recovered rule on the opposite sign has the reciprocal-reflection
kernel that the original solution determines. Inversion here is totalized. -/
theorem specified_dual {I : Type} (f : Family I) (hf : Specified I f) (compact : Bool) :
    dual (f.1 compact) = f.1 (!compact) := by
  rw [specified_eq_selected f hf]
  change dual (toNativeKernel ((Geometry.solution I).val.1 compact)) =
    toNativeKernel ((Geometry.solution I).val.1 (!compact))
  rw [dual_transport,Geometry.dual_return]

end Concise.NativeSelectedFamily
