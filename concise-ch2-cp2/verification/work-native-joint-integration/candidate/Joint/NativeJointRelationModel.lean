import NativeJointSourceModel
import Drk.Papers.NoFreeParameters.ReproductiveSpecificationSymmetry

/-! The ordinary interpretation of the literal joint sentence has exactly the
source Specification, including its one shared companion and all finite
presentations. This is a semantic equivalence, not proof-checker acceptance. -/
noncomputable section
namespace Concise.NativeJointRelationModel
open NativeSectionRows NativeJointSourceModel
open Drk.FPL.GlobalReturnSuccessor Drk.FPL.IntrinsicPhaseSuccessor
open Drk.FPL.KernelJetCarrier Drk.FPL.CommutatorSelection
open Drk.FPL.GeneratedSectionPresentations Drk.FPL.ReproductiveSpecificationSymmetry

/-- Literal coordinates of pairBlock plus its trace times the identity. -/
def applyReturn (u v z : Point) : Point :=
  let a := u.1 * star v.1 - v.1 * star u.1
  let b := u.1 * star v.2 - v.1 * star u.2
  let c := u.2 * star v.1 - v.2 * star u.1
  let d := u.2 * star v.2 - v.2 * star u.2
  ((a + (a + d)) * z.1 + b * z.2, c * z.1 + (d + (a + d)) * z.2)

theorem applyReturn_eq (u v z : Point) :
    applyReturn u v z = pairOf ((tangentGenerator (pointOf u) (pointOf v)).mulVec (pointOf z)) := by
  apply Prod.ext <;>
    simp [applyReturn, pairOf, pointOf, tangentGenerator, pairBlock, Matrix.mulVec,
      dotProduct, Matrix.trace, Matrix.diag, Fin.sum_univ_two] <;> left <;> ring

theorem pointOf_applyReturn (u v z : Point) :
    pointOf (applyReturn u v z) =
      (tangentGenerator (pointOf u) (pointOf v)).mulVec (pointOf z) := by
  rw [applyReturn_eq, pointOf_pairOf]

def rowsSection (compact : Bool) (rows : List Row) : RawSection :=
  fun z => evalRows compact rows (pointOf z)

def movedRowsSection (compact : Bool) (u v : Point) (rows : List Row) : RawSection :=
  fun z => rows.foldr (fun row acc => row.1 *
    kernel compact 3 (pointOf z) (pointOf (applyReturn u v row.2)) + acc) 0

theorem movedRowsSection_eq (compact : Bool) (u v : Point) (rows : List Row) :
    movedRowsSection compact u v rows = fun z =>
      (pairSumWith (fun w => kernelSection compact 3
        ((tangentGenerator (pointOf u) (pointOf v)).mulVec (pointOf w))) rows) (pointOf z) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    funext z
    have hz := congrFun ih z
    simpa only [movedRowsSection, pairSumWith, List.foldr_cons, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, kernelSection, pointOf_applyReturn] using
      congrArg (fun x => row.1 * kernel compact 3 (pointOf z)
        ((tangentGenerator (pointOf u) (pointOf v)).mulVec (pointOf row.2)) + x) hz

theorem section_readout_injective {f g : Section}
    (h : (fun z => f (pointOf z)) = (fun z => g (pointOf z))) : f = g := by
  funext z
  have hz := congrFun h (pairOf z)
  simpa only [pointOf_pairOf] using hz

/-- Every list presentation is quantified, with no preferred expansion. -/
theorem all_rows_iff (compact : Bool) (f : sectionSpan compact) (g : Section) (u v : Point) :
    (∀ rows, (fun z => (f : Section) (pointOf z)) = rowsSection compact rows →
      (fun z => g (pointOf z)) = movedRowsSection compact u v rows) ↔
    ∀ p : Expansion compact f, g = Finsupp.linearCombination ℂ
      (fun w => kernelSection compact 3
        ((tangentGenerator (pointOf u) (pointOf v)).mulVec w)) p.val := by
  let atoms : Point → Section := fun w => kernelSection compact 3
    ((tangentGenerator (pointOf u) (pointOf v)).mulVec (pointOf w))
  have bridge := all_pair_rows_iff_all_expansions compact f atoms g
  simp only [atoms, pointOf_pairOf] at bridge
  constructor
  · intro h p
    have hp := bridge.mp (fun rows hf => ?_) p
    · exact hp.symm
    · have he := h rows (funext hf)
      rw [movedRowsSection_eq] at he
      exact (section_readout_injective he).symm
  · intro h rows hf
    have he := bridge.mpr (fun p => (h p).symm) rows (congrFun hf)
    rw [movedRowsSection_eq]
    exact congrArg (fun k : Section => fun z => k (pointOf z)) he.symm

def Companion (δ : ℂ) (u v : Point) : Prop :=
  star u.1 * v.1 + star u.2 * v.2 = 0 ∧ u.1 * v.2 - u.2 * v.1 = δ

theorem companion_iff (δ : ℂ) (u v : Point) :
    Companion δ u v ↔ NativeCompanionMeaning.CompanionRelation δ (pointOf u) (pointOf v) := by
  simp [Companion, NativeCompanionMeaning.CompanionRelation, pointOf,
    Fin.sum_univ_two, Matrix.det_fin_two, mul_comm]

def OutputFields {Index : Type*} (compact : Bool) (s : RawState Index)
    (y : RawOutput Index) (v : Point) : Prop :=
  y.1 = (fun z w => s.1 (applyReturn s.2.2.1 v z) (applyReturn s.2.2.1 v w)) ∧
  y.2.1 = y.1 ∧ y.2.2.1 = s.2.1 ∧
  y.2.2.2.1 = applyReturn s.2.2.1 v s.2.2.1 ∧
  ∀ i rows, s.2.2.2 i = rowsSection compact rows →
    y.2.2.2.2 i = movedRowsSection compact s.2.2.1 v rows

def Relation {Index : Type*} (compact : Bool) (s : RawState Index)
    (y : RawOutput Index) : Prop :=
  NativeJointSourceModel.Generated compact y.2 ∧ Admitted compact s ∧
    ∃ v, Companion s.2.1 s.2.2.1 v ∧ OutputFields compact s y v

theorem admitted_toRaw_iff {compact : Bool} {Index : Type*} (s : State compact Index) :
    Admitted compact (toRaw s) ↔ GluedAdmitted compact Index s := by
  have h := admitted_iff (toRaw s) (generated_toRaw s)
  rwa [toSource_toRaw] at h

theorem outputFields_toRaw_iff {compact : Bool} {Index : Type*}
    (s : State compact Index) (y : Kernel × State compact Index) (v : Point) :
    OutputFields compact (toRaw s) (toRawOutput y) v ↔
    y.1 = (fun z w => s.kernelIn
      ((tangentGenerator s.direction (pointOf v)).mulVec z)
      ((tangentGenerator s.direction (pointOf v)).mulVec w)) ∧
    y.2.kernelIn = y.1 ∧ y.2.phase = s.phase ∧
    y.2.direction = (tangentGenerator s.direction (pointOf v)).mulVec s.direction ∧
    ∀ i (p : Expansion compact (s.content i)), (y.2.content i : Section) =
      Finsupp.linearCombination ℂ (fun w => kernelSection compact 3
        ((tangentGenerator s.direction (pointOf v)).mulVec w)) p.val := by
  constructor
  · rintro ⟨hk, hi, hp, hd, hc⟩
    refine ⟨?_, ?_, hp, ?_, ?_⟩
    · funext z w
      have he := congrFun (congrFun hk (pairOf z)) (pairOf w)
      change y.1 (pointOf (pairOf z)) (pointOf (pairOf w)) =
        s.kernelIn (pointOf (applyReturn (pairOf s.direction) v (pairOf z)))
          (pointOf (applyReturn (pairOf s.direction) v (pairOf w))) at he
      simpa only [pointOf_applyReturn, pointOf_pairOf] using he
    · funext z w
      have he := congrFun (congrFun hi (pairOf z)) (pairOf w)
      change y.2.kernelIn (pointOf (pairOf z)) (pointOf (pairOf w)) =
        y.1 (pointOf (pairOf z)) (pointOf (pairOf w)) at he
      simpa only [pointOf_pairOf] using he
    · have he := congrArg pointOf hd
      change pointOf (pairOf y.2.direction) =
        pointOf (applyReturn (pairOf s.direction) v (pairOf s.direction)) at he
      simpa only [pointOf_applyReturn, pointOf_pairOf] using he
    · intro i p
      have he := (all_rows_iff compact (s.content i) (y.2.content i)
        (pairOf s.direction) v).mp (hc i) p
      simpa only [pointOf_pairOf] using he
  · rintro ⟨hk, hi, hp, hd, hc⟩
    refine ⟨?_, ?_, hp, ?_, ?_⟩
    · funext z w
      change y.1 (pointOf z) (pointOf w) =
        s.kernelIn (pointOf (applyReturn (pairOf s.direction) v z))
          (pointOf (applyReturn (pairOf s.direction) v w))
      rw [pointOf_applyReturn, pointOf_applyReturn, pointOf_pairOf, hk]
    · funext z w
      exact congrFun (congrFun hi (pointOf z)) (pointOf w)
    · change pairOf y.2.direction = applyReturn (pairOf s.direction) v (pairOf s.direction)
      rw [applyReturn_eq, pointOf_pairOf, hd]
    · intro i
      apply (all_rows_iff compact (s.content i) (y.2.content i) (pairOf s.direction) v).mpr
      simpa only [pointOf_pairOf] using hc i

/-- Exact equivalence of the complete raw relation and the source definition. -/
theorem relation_toRaw_iff {compact : Bool} {Index : Type*}
    (s : State compact Index) (y : Kernel × State compact Index) :
    Relation compact (toRaw s) (toRawOutput y) ↔ Specification s y := by
  constructor
  · rintro ⟨_, hs, v, hv, hy⟩
    have hcomp := (companion_iff s.phase (pairOf s.direction) v).mp hv
    rw [pointOf_pairOf] at hcomp
    exact ⟨(admitted_toRaw_iff s).mp hs, pointOf v, hcomp.1, hcomp.2,
      (outputFields_toRaw_iff s y v).mp hy⟩
  · rintro ⟨hs, μ, ho, hdet, hy⟩
    refine ⟨generated_toRaw y.2, (admitted_toRaw_iff s).mpr hs, pairOf μ, ?_, ?_⟩
    · apply (companion_iff s.phase (pairOf s.direction) (pairOf μ)).mpr
      simpa only [pointOf_pairOf] using
        (show NativeCompanionMeaning.CompanionRelation s.phase s.direction μ from ⟨ho, hdet⟩)
    · apply (outputFields_toRaw_iff s y (pairOf μ)).mpr
      simpa only [pointOf_pairOf] using hy

/-- No raw-state restriction beyond the explicitly encoded finite generation. -/
theorem relation_iff {compact : Bool} {Index : Type*}
    (s : RawState Index) (hs : NativeJointSourceModel.Generated compact s)
    (y : RawOutput Index) (hy : NativeJointSourceModel.Generated compact y.2) :
    Relation compact s y ↔ Specification (toSource s hs) (toSourceOutput y hy) := by
  have h := relation_toRaw_iff (toSource s hs) (toSourceOutput y hy)
  rwa [toRaw_toSource, toRaw_toSourceOutput] at h

theorem sourceOutput_eq_of_readout {compact : Bool} {Index : Type*}
    (z : Kernel × State compact Index) (y : RawOutput Index)
    (hy : NativeJointSourceModel.Generated compact y.2) (h : toRawOutput z = y) :
    z = toSourceOutput y hy := by
  subst y
  exact (toSource_toRawOutput z).symm

theorem relation_sourceOutput_iff {compact : Bool} {Index : Type*}
    (s : RawState Index) (hs : NativeJointSourceModel.Generated compact s)
    (y : Kernel × State compact Index) :
    Relation compact s (toRawOutput y) ↔ Specification (toSource s hs) y := by
  have h := relation_toRaw_iff (toSource s hs) y
  rwa [toRaw_toSource] at h

/-- Uniqueness is of the entire output, not of separately chosen fields. -/
theorem uniqueOutput_iff {compact : Bool} {Index : Type*}
    (s : RawState Index) (hs : NativeJointSourceModel.Generated compact s) :
    (∃! y, Relation compact s y) ↔ ∃! y, Specification (toSource s hs) y := by
  constructor
  · rintro ⟨y, hy, hu⟩
    refine ⟨toSourceOutput y hy.1, (relation_iff s hs y hy.1).mp hy, ?_⟩
    intro z hz
    exact sourceOutput_eq_of_readout z y hy.1
      (hu (toRawOutput z) ((relation_sourceOutput_iff s hs z).mpr hz))
  · rintro ⟨y, hy, hu⟩
    refine ⟨toRawOutput y, (relation_sourceOutput_iff s hs y).mpr hy, ?_⟩
    intro z hz
    have he := hu (toSourceOutput z hz.1) ((relation_iff s hs z hz.1).mp hz)
    have hr := congrArg toRawOutput he
    simpa only [toRaw_toSourceOutput] using hr

def Sentence (Index : Type*) : Prop :=
  ∀ (compact : Bool) (s : RawState Index),
    NativeJointSourceModel.Generated compact s ∧ Admitted compact s →
      ∃! y, Relation compact s y

/-- Exact whole-sentence equivalence, uniform in the Index type, including empty Index. -/
theorem sentence_iff (Index : Type*) : Sentence Index ↔
    ∀ (compact : Bool) (s : State compact Index), GluedAdmitted compact Index s →
      ∃! y, Specification s y := by
  constructor
  · intro h compact s hs
    have he := (uniqueOutput_iff (toRaw s) (generated_toRaw s)).mp
      (h compact (toRaw s) ⟨generated_toRaw s, (admitted_toRaw_iff s).mpr hs⟩)
    simpa only [toSource_toRaw] using he
  · intro h compact s hs
    exact (uniqueOutput_iff s hs.1).mpr
      (h compact (toSource s hs.1) ((admitted_iff s hs.1).mp hs.2))

end Concise.NativeJointRelationModel
