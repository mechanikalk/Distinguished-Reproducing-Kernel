import NativeSectionRows
import Concise.NativeFrameKernelMeaning

/-! Raw product/function states match the source's section-subtype states
exactly when every content function has a finite row presentation. This bridge
is uniform in the external Index type, including the empty type. -/
noncomputable section
namespace Concise.NativeJointSourceModel
open Drk.FPL.GlobalReturnSuccessor Drk.FPL.IntrinsicPhaseSuccessor
open Drk.FPL.KernelJetCarrier NativeSectionRows

abbrev RawSection := Point → ℂ
abbrev RawKernel := Point → RawSection
abbrev RawState (Index : Type*) := RawKernel × (ℂ × (Point × (Index → RawSection)))
abbrev RawOutput (Index : Type*) := RawKernel × RawState Index

def Generated (compact : Bool) {Index : Type*} (s : RawState Index) : Prop :=
  ∀ i, PairGenerated compact (s.2.2.2 i)

def toRaw {compact : Bool} {Index : Type*} (s : State compact Index) : RawState Index :=
  (fun z w => s.kernelIn (pointOf z) (pointOf w), s.phase, pairOf s.direction,
    fun i z => (s.content i : Section) (pointOf z))

theorem generated_toRaw {compact : Bool} {Index : Type*} (s : State compact Index) :
    Generated compact (toRaw s) := by
  intro i
  exact (pairGenerated_iff_mem compact (s.content i)).2 (s.content i).property

theorem content_mem {compact : Bool} {Index : Type*} (s : RawState Index)
    (h : Generated compact s) (i : Index) :
    (fun z : Vec => s.2.2.2 i (pairOf z)) ∈ sectionSpan compact := by
  apply (pairGenerated_iff_mem compact _).1
  simpa only [pairOf_pointOf] using h i

def toSource {compact : Bool} {Index : Type*} (s : RawState Index)
    (h : Generated compact s) : State compact Index where
  kernelIn := fun z w => s.1 (pairOf z) (pairOf w)
  phase := s.2.1
  direction := pointOf s.2.2.1
  content := fun i => ⟨fun z => s.2.2.2 i (pairOf z), content_mem s h i⟩

theorem toRaw_toSource {compact : Bool} {Index : Type*} (s : RawState Index)
    (h : Generated compact s) : toRaw (toSource s h) = s := by
  rcases s with ⟨k, δ, ν, f⟩
  apply Prod.ext
  · funext z w
    change k (pairOf (pointOf z)) (pairOf (pointOf w)) = k z w
    rw [pairOf_pointOf, pairOf_pointOf]
  · apply Prod.ext rfl
    apply Prod.ext (pairOf_pointOf ν)
    funext i z
    change f i (pairOf (pointOf z)) = f i z
    rw [pairOf_pointOf]

theorem state_ext {compact : Bool} {Index : Type*} {s t : State compact Index}
    (hk : s.kernelIn = t.kernelIn) (hp : s.phase = t.phase)
    (hd : s.direction = t.direction) (hc : s.content = t.content) : s = t := by
  cases s
  cases t
  cases hk
  cases hp
  cases hd
  cases hc
  rfl

theorem toSource_toRaw {compact : Bool} {Index : Type*} (s : State compact Index) :
    toSource (toRaw s) (generated_toRaw s) = s := by
  apply state_ext
  · funext z w
    change s.kernelIn (pointOf (pairOf z)) (pointOf (pairOf w)) = s.kernelIn z w
    rw [pointOf_pairOf, pointOf_pairOf]
  · rfl
  · exact pointOf_pairOf s.direction
  · funext i
    apply Subtype.ext
    funext z
    change (s.content i : Section) (pointOf (pairOf z)) = (s.content i : Section) z
    rw [pointOf_pairOf]

def Admitted (compact : Bool) {Index : Type*} (s : RawState Index) : Prop :=
  s.1 = (fun z w => kernel compact 3 (pointOf z) (pointOf w)) ∧
    star s.2.1 * s.2.1 = 1 ∧
    star s.2.2.1.1 * s.2.2.1.1 + star s.2.2.1.2 * s.2.2.1.2 = 1

theorem kernel_condition_iff {compact : Bool} {Index : Type*} (s : RawState Index)
    (h : Generated compact s) :
    s.1 = (fun z w => kernel compact 3 (pointOf z) (pointOf w)) ↔
      (toSource s h).kernelIn = kernel compact 3 := by
  constructor
  · intro hk
    funext z w
    change s.1 (pairOf z) (pairOf w) = kernel compact 3 z w
    rw [hk, pointOf_pairOf, pointOf_pairOf]
  · intro hk
    funext z w
    have he := congrFun (congrFun hk (pointOf z)) (pointOf w)
    change s.1 (pairOf (pointOf z)) (pairOf (pointOf w)) =
      kernel compact 3 (pointOf z) (pointOf w) at he
    simpa only [pairOf_pointOf] using he

theorem direction_condition_iff {compact : Bool} {Index : Type*} (s : RawState Index)
    (h : Generated compact s) :
    star s.2.2.1.1 * s.2.2.1.1 + star s.2.2.1.2 * s.2.2.1.2 = 1 ↔
      (∑ i, Complex.normSq ((toSource s h).direction i)) = 1 := by
  simpa [toSource, pointOf, Fin.sum_univ_two] using
    NativeCompanionMeaning.coordinate_unit_iff s.2.2.1.1 s.2.2.1.2

theorem admitted_iff {compact : Bool} {Index : Type*} (s : RawState Index)
    (h : Generated compact s) :
    Admitted compact s ↔ GluedAdmitted compact Index (toSource s h) := by
  exact and_congr (kernel_condition_iff s h)
    (and_congr (NativeFrameKernelMeaning.phase_unit_iff s.2.1) (direction_condition_iff s h))

def toRawOutput {compact : Bool} {Index : Type*} (y : Kernel × State compact Index) : RawOutput Index :=
  (fun z w => y.1 (pointOf z) (pointOf w), toRaw y.2)

def toSourceOutput {compact : Bool} {Index : Type*} (y : RawOutput Index)
    (h : Generated compact y.2) : Kernel × State compact Index :=
  (fun z w => y.1 (pairOf z) (pairOf w), toSource y.2 h)

theorem toRaw_toSourceOutput {compact : Bool} {Index : Type*} (y : RawOutput Index)
    (h : Generated compact y.2) : toRawOutput (toSourceOutput y h) = y := by
  apply Prod.ext
  · funext z w
    change y.1 (pairOf (pointOf z)) (pairOf (pointOf w)) = y.1 z w
    rw [pairOf_pointOf, pairOf_pointOf]
  · exact toRaw_toSource y.2 h

theorem toSource_toRawOutput {compact : Bool} {Index : Type*} (y : Kernel × State compact Index) :
    toSourceOutput (toRawOutput y) (generated_toRaw y.2) = y := by
  apply Prod.ext
  · funext z w
    change y.1 (pointOf (pairOf z)) (pointOf (pairOf w)) = y.1 z w
    rw [pointOf_pairOf, pointOf_pairOf]
  · exact toSource_toRaw y.2

end Concise.NativeJointSourceModel
