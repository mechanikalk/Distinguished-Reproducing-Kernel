import NativeJointSignedReturn

/-! The native joint certificate gives a unique signed family on the whole
generated and admitted domain. The input type is inhabited on each sign
and every unit phase occurs there. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeJointSigned
open NativeCompletedPointGeometry
open NativeCauchyScalars (star)
open NativeCompletedDatumBridge (scalarOps)
abbrev Input (face : Bool) (I : Type) := {s : NState I //
  NativeJointGenericSentence.Generated scalarOps face s ∧
  NativeJointGenericSentence.Admitted scalarOps face s}
abbrev Family (I : Type) := (Bool → NKernel) × ((face : Bool) → Input face I → NState I)

def Specified (I : Type) (f : Family I) : Prop :=
  ∀ face, f.1 face ≠ (fun _ _ => 0) ∧ ∀ s : Input face I,
    NativeJointGenericSentence.Relation scalarOps face s.val (f.1 face,f.2 face s)

theorem kernel_origin (face : Bool) : canonical face origin origin=1 := by
  rw [kernel_eq]
  have h : pairing origin origin=0 := by unfold pairing origin; grind
  rw [h]
  have he := NativeSelection.kernel_zero (m := 2) face (NativeSelection.zeroVec 2)
  unfold NativeSelection.kernel at he
  rw [NativeSelection.overlap_zero] at he
  exact he

theorem kernel_nonzero (face : Bool) : canonical face ≠ (fun _ _ => 0) := by
  intro h
  exact NativeCauchyScalars.zero_ne_one ((congrFun (congrFun h origin) origin).symm.trans
    (kernel_origin face))

/-- No existential content premise is required, including for empty index types.
Each section is given by a singleton row at a center specified by the caller. -/
def frameInput (face : Bool) {I : Type} (d : Scalar) (hd : PhaseUnit d)
    (u : Point) (hu : pointNorm u=1) (centers : I → Point) : Input face I :=
  ⟨(canonical face,d,u,fun i => NativeJointGenericSentence.rowsSection
    (Index := I) scalarOps face [((1 : Scalar),centers i)]),
    fun i => ⟨[((1 : Scalar),centers i)],rfl⟩,rfl,hd,hu⟩

def seed (face : Bool) (I : Type) : Input face I :=
  frameInput face 1 one_phase_unit firstAxis firstAxis_unit (fun _ => origin)

theorem phase_iff_input (face : Bool) (I : Type) (d : Scalar) :
    PhaseUnit d ↔ ∃ s : Input face I, s.val.2.1=d := by
  constructor
  · intro h
    exact ⟨frameInput face d h firstAxis firstAxis_unit (fun _ => origin),rfl⟩
  · rintro ⟨s,hs⟩
    rw [← hs]
    exact s.property.2.2.1

theorem joint {face : Bool} {I : Type} (s : Input face I) :
    ∃ y : NOutput I, NativeJointGenericSentence.Relation scalarOps face s.val y ∧
      ∀ z, NativeJointGenericSentence.Relation scalarOps face s.val z → z=y :=
  NativeCompletedJointMeaning.completed_datum_sentence I ⟨face⟩ s.val s.property

def output {face : Bool} {I : Type} (s : Input face I) : NOutput I :=
  Classical.choose (joint s)

theorem output_relation {face : Bool} {I : Type} (s : Input face I) :
    NativeJointGenericSentence.Relation scalarOps face s.val (output s) :=
  (Classical.choose_spec (joint s)).1

theorem output_unique {face : Bool} {I : Type} (s : Input face I) (z : NOutput I)
    (hz : NativeJointGenericSentence.Relation scalarOps face s.val z) : z=output s :=
  (Classical.choose_spec (joint s)).2 z hz

def successor {face : Bool} {I : Type} (s : Input face I) : Input face I :=
  ⟨(output s).2,(output_relation s).1,(exact_return (output_relation s)).2⟩

theorem output_eq {face : Bool} {I : Type} (s : Input face I) :
    output s=(canonical face,(successor s).val) :=
  Prod.ext (exact_return (output_relation s)).1 rfl

theorem relation_iff {face : Bool} {I : Type} (s : Input face I) (y : NOutput I) :
    NativeJointGenericSentence.Relation scalarOps face s.val y ↔
      y=(canonical face,(successor s).val) :=
  ⟨fun h => (output_unique s y h).trans (output_eq s),
    fun h => (h.trans (output_eq s).symm).symm ▸ output_relation s⟩

def selected (I : Type) : Family I := (canonical,fun _ s => (successor s).val)

theorem selected_specified (I : Type) : Specified I (selected I) :=
  fun face => ⟨kernel_nonzero face,fun s => (relation_iff s _).mpr rfl⟩

theorem specified_eq_selected {I : Type} (f : Family I) (hf : Specified I f) :
    f=selected I := by
  apply Prod.ext
  · funext face
    exact (exact_return ((hf face).2 (seed face I))).1
  · funext face s
    exact congrArg Prod.snd ((relation_iff s _).mp ((hf face).2 s))

theorem exists_unique_specified (I : Type) :
    ∃ f : Family I, Specified I f ∧ ∀ g, Specified I g → g=f :=
  ⟨selected I,selected_specified I,specified_eq_selected⟩

def dual (k : NKernel) : NKernel :=
  fun z w => NativeCauchyScalarInverse.inverse (k z (pointNeg w))

theorem dual_canonical (face : Bool) : dual (canonical face)=canonical (!face) := by
  funext z w
  rw [dual,kernel_eq,kernel_eq]
  have h : pairing (pointNeg w) z = -pairing w z := by
    simp only [pointNeg,pairing,star_neg]
    grind
  rw [h]
  cases face
  · change NativeCauchyScalarInverse.inverse (NativeCauchyScalarInverse.inverse
      ((1- -pairing w z)^3)) = (1+pairing w z)^3
    rw [NativeCauchyScalarInverse.inverse_inverse,show 1- -pairing w z=1+pairing w z by grind]
  · rfl

theorem specified_dual {I : Type} (f : Family I) (hf : Specified I f) (face : Bool) :
    dual (f.1 face) = f.1 (!face) := by
  rw [specified_eq_selected f hf]
  exact dual_canonical face

end Concise.NativeJointSigned
