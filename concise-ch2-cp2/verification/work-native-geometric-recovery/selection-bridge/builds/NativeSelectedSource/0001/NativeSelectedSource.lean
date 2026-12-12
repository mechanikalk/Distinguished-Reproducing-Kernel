import NativeSelectedReturn
import NativeCompletedJointMeaning

/-! Transport every original finite-presentation source to the completed field.
The joint certificate determines its entire output, which agrees with the
actual shared-return successor on the original admitted domain. -/
noncomputable section
set_option maxHeartbeats 0
namespace Concise.NativeSelectedSource
open NativeCauchyScalars (CompletedScalar)
open NativeCauchyComplexEquivalence (readout fromComplex readout_injective readout_fromComplex)
open NativeCompletedPointGeometry (Point PhaseUnit phaseCompanion pointNorm)
open NativeCompletedComplexGeometry
open NativeSelectedReturn
open NativeCompletedDatumBridge (scalarOps)
open Drk.FPL
open Drk.FPL.GlobalReturnSuccessor
open Drk.FPL.IntrinsicPhaseSuccessor
open Drk.FPL.KernelJetCarrier (kernel kernelSection)

abbrev NState (Index : Type) := NativeJointGenericSentence.State
  (Scalar := CompletedScalar) (Index := Index)
abbrev NOutput (Index : Type) := NativeJointGenericSentence.Output
  (Scalar := CompletedScalar) (Index := Index)
abbrev NRow := CompletedScalar × Point

def toNativeKernel (K : Kernel) (z w : Point) : CompletedScalar :=
  fromComplex (K (pointReadout z) (pointReadout w))

def toNative {compact : Bool} {Index : Type} (s : State compact Index) : NState Index :=
  (toNativeKernel s.kernelIn, fromComplex s.phase, pointFromComplex s.direction,
    fun i z => fromComplex ((s.content i : Section) (pointReadout z)))

def toNativeRow (r : NativeSectionRows.Row) : NRow :=
  (fromComplex r.1, pointFromComplex (NativeSectionRows.pointOf r.2))

theorem readout_rows (compact : Bool) (rows : List NativeSectionRows.Row) (z : Point) :
    readout (NativeJointGenericSentence.rowsSection (Index := Unit) scalarOps compact
      (rows.map toNativeRow) z) = NativeSectionRows.evalRows compact rows (pointReadout z) := by
  induction rows with
  | nil => exact read_zero
  | cons r rows ih =>
    change readout (NativeCauchyScalars.add (NativeCauchyScalars.mul (toNativeRow r).1
      (NativeJointGenericSentence.kernel (Index := Unit) scalarOps compact z (toNativeRow r).2))
      (NativeJointGenericSentence.rowsSection (Index := Unit) scalarOps compact
        (rows.map toNativeRow) z)) = _
    rw [read_add,read_mul,kernel_readout,ih]
    simp only [toNativeRow,readout_fromComplex,pointReadout_fromComplex,
      NativeSectionRows.evalRows,List.foldr_cons]

/-- Every original indexed section has actual finite native rows. -/
theorem generated {compact : Bool} {Index : Type} (s : State compact Index) :
    NativeJointGenericSentence.Generated scalarOps compact (toNative s) := by
  intro i
  obtain ⟨rows,hrows⟩ :=
    (NativeSectionRows.generated_iff_mem compact (s.content i)).mpr (s.content i).property
  refine ⟨rows.map toNativeRow, ?_⟩
  funext z
  apply readout_injective
  change readout (fromComplex ((s.content i : Section) (pointReadout z))) =
    readout (NativeJointGenericSentence.rowsSection (Index := Unit) scalarOps compact
      (rows.map toNativeRow) z)
  rw [readout_fromComplex,readout_rows,← NativeSectionRows.rowSection_apply,hrows]

theorem toNative_canonical (compact : Bool) :
    toNativeKernel (kernel compact 3) = nativeKernel compact := by
  funext z w
  apply readout_injective
  exact (readout_fromComplex _).trans (kernel_readout compact z w).symm

theorem admitted_iff {compact : Bool} {Index : Type} (s : State compact Index) :
    NativeJointGenericSentence.Admitted scalarOps compact (toNative s) ↔
      GluedAdmitted compact Index s := by
  change (toNativeKernel s.kernelIn = nativeKernel compact ∧
    PhaseUnit (fromComplex s.phase) ∧ pointNorm (pointFromComplex s.direction)=1) ↔
    s.kernelIn = kernel compact 3 ∧ ‖s.phase‖=1 ∧ ∑ i, Complex.normSq (s.direction i)=1
  rw [phaseUnit_norm,direction_norm,readout_fromComplex,pointReadout_fromComplex]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h
    funext z w
    have he := congrFun (congrFun h (pointFromComplex z)) (pointFromComplex w)
    have hr := congrArg readout he
    simpa only [toNativeKernel,nativeKernel,readout_fromComplex,kernel_readout,
      pointReadout_fromComplex] using hr
  · intro h
    rw [h,toNative_canonical]

/-- The single actual generator transforms each summand regardless of repeated
centers or coefficients. -/
theorem moved_rows (compact : Bool) (d : CompletedScalar) (u z : Point) (rows : List NRow) :
    let Q := sharedReturn (readout d) (pointReadout u)
    readout (NativeJointGenericSentence.movedRowsSection (Index := Unit) scalarOps
      compact u (phaseCompanion d u) rows z) =
    readout (NativeJointGenericSentence.rowsSection (Index := Unit) scalarOps compact rows
      (pointFromComplex (Q.conjTranspose.mulVec (pointReadout z)))) := by
  dsimp only
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    let Q := sharedReturn (readout d) (pointReadout u)
    let z' := pointFromComplex (Q.conjTranspose.mulVec (pointReadout z))
    change readout (NativeCauchyScalars.add (NativeCauchyScalars.mul r.1
      (NativeJointGenericSentence.kernel (Index := Unit) scalarOps compact z (nativeReturn d u r.2)))
      (NativeJointGenericSentence.movedRowsSection (Index := Unit) scalarOps
        compact u (phaseCompanion d u) rows z)) =
      readout (NativeCauchyScalars.add (NativeCauchyScalars.mul r.1
        (NativeJointGenericSentence.kernel (Index := Unit) scalarOps compact z' r.2))
        (NativeJointGenericSentence.rowsSection (Index := Unit) scalarOps compact rows z'))
    rw [read_add,read_add,read_mul,read_mul,kernel_readout,kernel_readout,ih,
      nativeReturn_readout]
    have h := congrFun (KernelSectionTransport.pullback_section compact 3 Q
      (pointReadout r.2)) (pointReadout z)
    change kernel compact 3 (Q.conjTranspose.mulVec (pointReadout z)) (pointReadout r.2) =
      kernel compact 3 (pointReadout z) (Q.mulVec (pointReadout r.2)) at h
    unfold z'
    rw [pointReadout_fromComplex,h]

def nativeOutput {compact : Bool} {Index : Type} (s : State compact Index) : NOutput Index :=
  (toNativeKernel (gluedKernel compact Index s),toNative (gluedStep compact Index s))

theorem actual_relation {compact : Bool} {Index : Type} (s : State compact Index)
    (hs : GluedAdmitted compact Index s) :
    NativeJointGenericSentence.Relation scalarOps compact (toNative s) (nativeOutput s) := by
  let d := fromComplex s.phase
  let u := pointFromComplex s.direction
  have hdir : pointNorm u=1 := (direction_norm _).mpr (by
    rw [show pointReadout u = s.direction from pointReadout_fromComplex _]; exact hs.2.2)
  have hact (z : Point) : pointReadout (nativeReturn d u z) =
      (sharedReturn s.phase s.direction).mulVec (pointReadout z) := by
    rw [nativeReturn_readout]
    simp only [d,u,readout_fromComplex,pointReadout_fromComplex]
  refine ⟨generated _,(admitted_iff s).mpr hs,phaseCompanion d u,
    NativeCompletedDatumBridge.native_companion Index (toNative s) hdir,?_,rfl,rfl,?_,?_⟩
  · funext z w
    change fromComplex (s.kernelIn ((sharedReturn s.phase s.direction).mulVec (pointReadout z))
      ((sharedReturn s.phase s.direction).mulVec (pointReadout w))) =
      fromComplex (s.kernelIn (pointReadout (nativeReturn d u z)) (pointReadout (nativeReturn d u w)))
    rw [hact,hact]
  · apply pointEquivalence.injective
    change pointReadout (pointFromComplex ((sharedReturn s.phase s.direction).mulVec s.direction)) =
      pointReadout (nativeReturn d u u)
    rw [pointReadout_fromComplex,hact,show pointReadout u=s.direction from pointReadout_fromComplex _]
  · intro i rows hr
    funext z
    apply readout_injective
    change readout (fromComplex ((s.content i : Section)
        ((sharedReturn s.phase s.direction).conjTranspose.mulVec (pointReadout z)))) =
      readout (NativeJointGenericSentence.movedRowsSection (Index := Unit) scalarOps
        compact u (phaseCompanion d u) rows z)
    rw [readout_fromComplex,moved_rows]
    let z' := pointFromComplex ((sharedReturn (readout d) (pointReadout u)).conjTranspose.mulVec
      (pointReadout z))
    have he := congrArg readout (congrFun hr z')
    change readout (fromComplex ((s.content i : Section) (pointReadout z'))) =
      readout (NativeJointGenericSentence.rowsSection (Index := Unit) scalarOps compact rows z') at he
    rw [← he,readout_fromComplex]
    simp only [z',pointReadout_fromComplex,d,u,readout_fromComplex]

/-- The original checked full joint sentence identifies the whole output,
including all its contents, with the transported actual successor. -/
theorem relation_iff_actual_output {compact : Bool} {Index : Type} (s : State compact Index)
    (hs : GluedAdmitted compact Index s) (y : NOutput Index) :
    NativeJointGenericSentence.Relation scalarOps compact (toNative s) y ↔ y=nativeOutput s := by
  obtain ⟨_,_,hu⟩ := NativeCompletedJointMeaning.completed_datum_sentence Index
    ⟨compact⟩ (toNative s) ⟨generated s,(admitted_iff s).mpr hs⟩
  exact ⟨fun hy => (hu y hy).trans (hu _ (actual_relation s hs)).symm,
    fun he => he.symm ▸ actual_relation s hs⟩

end Concise.NativeSelectedSource
