import NativeSelectedSource

/-! The original state type is isomorphic to the finite-generation predicate
of the completed scalar interpretation. This is a comparison for the
specified state space, sign and index family. -/
noncomputable section
set_option maxHeartbeats 0
namespace Concise.NativeSelectedCoverage
open NativeCauchyScalars (CompletedScalar)
open NativeCauchyComplexEquivalence (readout fromComplex fromComplex_readout readout_fromComplex)
open NativeCompletedPointGeometry (Point)
open NativeCompletedComplexGeometry NativeSelectedReturn NativeSelectedSource
open NativeCompletedDatumBridge (scalarOps)
open Drk.FPL
open Drk.FPL.GlobalReturnSuccessor
open Drk.FPL.IntrinsicPhaseSuccessor
open Drk.FPL.ReproductiveSpecificationSymmetry

def originalRow (r : NRow) : NativeSectionRows.Row :=
  (readout r.1, NativeSectionRows.pairOf (pointReadout r.2))

theorem rows_roundtrip (rs : List NRow) : (rs.map originalRow).map toNativeRow = rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons,ih]
    simp only [originalRow,toNativeRow,fromComplex_readout,NativeSectionRows.pointOf_pairOf,
      pointFromComplex_readout]

def originalKernel (k : Point → Point → CompletedScalar) : Kernel :=
  fun z w => readout (k (pointFromComplex z) (pointFromComplex w))

theorem kernel_roundtrip (k : Point → Point → CompletedScalar) :
    toNativeKernel (originalKernel k) = k := by
  funext z w
  simp only [originalKernel, toNativeKernel, pointFromComplex_readout, fromComplex_readout]

theorem original_kernel_roundtrip (k : Kernel) : originalKernel (toNativeKernel k)=k := by
  funext z w
  simp only [originalKernel,toNativeKernel,pointReadout_fromComplex,readout_fromComplex]

theorem content_mem {compact : Bool} {Index : Type} (t : NState Index)
    (hg : NativeJointGenericSentence.Generated scalarOps compact t) (i : Index) :
    (fun z => readout (t.2.2.2 i (pointFromComplex z))) ∈ sectionSpan compact := by
  obtain ⟨rs,hr⟩ := hg i
  apply (NativeSectionRows.generated_iff_mem compact _).mp
  refine ⟨rs.map originalRow,?_⟩
  funext z
  rw [NativeSectionRows.rowSection_apply,hr]
  have h := readout_rows compact (rs.map originalRow) (pointFromComplex z)
  rw [pointReadout_fromComplex] at h
  exact h.symm.trans (congrArg (fun r : List NRow => readout
    (NativeJointGenericSentence.rowsSection (Index := Unit) scalarOps compact r (pointFromComplex z)))
    (rows_roundtrip rs))

def toOriginal {compact : Bool} {Index : Type} (t : NState Index)
    (hg : NativeJointGenericSentence.Generated scalarOps compact t) : State compact Index where
  kernelIn := originalKernel t.1
  phase := readout t.2.1
  direction := pointReadout t.2.2.1
  content := fun i => ⟨fun z => readout (t.2.2.2 i (pointFromComplex z)), content_mem t hg i⟩

theorem toNative_toOriginal {compact : Bool} {Index : Type} (t : NState Index)
    (hg : NativeJointGenericSentence.Generated scalarOps compact t) :
    toNative (toOriginal t hg) = t := by
  refine Prod.ext (kernel_roundtrip _) (Prod.ext (fromComplex_readout _)
    (Prod.ext (pointFromComplex_readout _) ?_))
  funext i z
  change fromComplex (readout (t.2.2.2 i (pointFromComplex (pointReadout z))))=_
  rw [pointFromComplex_readout,fromComplex_readout]

theorem toOriginal_toNative {compact : Bool} {Index : Type} (s : State compact Index) :
    toOriginal (toNative s) (generated s) = s := by
  refine NativeJointSourceModel.state_ext (original_kernel_roundtrip _) (readout_fromComplex _)
    (pointReadout_fromComplex _) ?_
  funext i
  apply Subtype.ext
  funext z
  change readout (fromComplex ((s.content i : Section) (pointReadout (pointFromComplex z))))=_
  rw [pointReadout_fromComplex,readout_fromComplex]

def stateEquivalence (compact : Bool) (Index : Type) :
    State compact Index ≃ {t : NState Index // NativeJointGenericSentence.Generated scalarOps compact t} where
  toFun := fun s => ⟨toNative s,generated s⟩
  invFun := fun t => toOriginal t.val t.property
  left_inv := toOriginal_toNative
  right_inv := fun t => Subtype.ext (toNative_toOriginal t.val t.property)

theorem toNative_injective {compact : Bool} {Index : Type} :
    Function.Injective (toNative (compact := compact) (Index := Index)) := by
  intro s t h
  exact (stateEquivalence compact Index).injective (Subtype.ext h)

def eventReadout {compact : Bool} {Index : Type} (y : Kernel × State compact Index) : NOutput Index :=
  (toNativeKernel y.1,toNative y.2)

theorem eventReadout_injective {compact : Bool} {Index : Type} :
    Function.Injective (eventReadout (compact := compact) (Index := Index)) := by
  intro y z h
  refine Prod.ext ?_ (toNative_injective (congrArg Prod.snd h))
  exact Function.LeftInverse.injective original_kernel_roundtrip (congrArg Prod.fst h)

/-- Full relation equivalence, including the case of nonadmitted inputs,
without fixing the proposed output to the actual successor beforehand. -/
theorem relation_iff_specification {compact : Bool} {Index : Type} (s : State compact Index)
    (y : Kernel × State compact Index) :
    NativeJointGenericSentence.Relation scalarOps compact (toNative s) (eventReadout y) ↔
      Specification s y := by
  rw [specification_iff_actual_output]
  constructor
  · intro h
    have hs := (admitted_iff s).mp h.2.1
    have he : y=(gluedKernel compact Index s,gluedStep compact Index s) :=
      eventReadout_injective ((relation_iff_actual_output s hs _).mp h)
    exact ⟨hs,congrArg some he.symm⟩
  · rintro ⟨hs,ha⟩
    apply (relation_iff_actual_output s hs _).mpr
    exact congrArg eventReadout (Option.some.inj ha).symm

/-- Every generated native source and every candidate native output satisfying
the relation come from a unique actual source and output of the same sign. -/
theorem native_event_iff {compact : Bool} {Index : Type} (t : NState Index)
    (hg : NativeJointGenericSentence.Generated scalarOps compact t) (y : NOutput Index) :
    NativeJointGenericSentence.Relation scalarOps compact t y ↔
    ∃! p : State compact Index × (Kernel × State compact Index),
      toNative p.1=t ∧ eventReadout p.2=y ∧ Specification p.1 p.2 := by
  constructor
  · intro h
    let z : Kernel × State compact Index := (originalKernel y.1,toOriginal y.2 h.1)
    have hz : eventReadout z=y := Prod.ext (kernel_roundtrip _) (toNative_toOriginal y.2 h.1)
    have ht := toNative_toOriginal t hg
    refine ⟨(toOriginal t hg,z),⟨ht,hz,?_⟩,?_⟩
    · apply (relation_iff_specification (toOriginal t hg) z).mp
      rwa [ht,hz]
    · intro p hp
      exact Prod.ext (toNative_injective (hp.1.trans ht.symm))
        (eventReadout_injective (hp.2.1.trans hz.symm))
  · rintro ⟨p,⟨ht,hz,hp⟩,_⟩
    rw [← ht,← hz]
    exact (relation_iff_specification p.1 p.2).mpr hp

end Concise.NativeSelectedCoverage
