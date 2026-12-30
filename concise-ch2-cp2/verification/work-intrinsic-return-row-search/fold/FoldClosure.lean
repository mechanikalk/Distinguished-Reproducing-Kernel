import FoldAdmission
import SignedNameAlias

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

open NativeIncidencePlane (Times)
open PencilMoves (zero_axis product_axis)
open Fibres ContactsTest Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

/-- The full trial and the named datum do not require separation away
    from the axis. A productive full reply exists on the original
    compact table precisely when those remaining names are thin. -/
theorem hs_admitted_productive (s : rax_solution Q e K L) (pin : DistinctAxis Q e) :
    ((∃ U, FullReply K U) ↔ Thin (Links K)) ∧
    ∀ U, FullReply K U → Agree K U ∧ hs_face U ∧ WholeComparison U ∧
      ∀ x y z, hs_mate U x y z ↔ L x y z := by
  obtain ⟨c,p,_⟩ := hs_exact_decode s pin (Links K) (.inl (fun _ _ => Iff.rfl))
  have valid := (hs_face_of s).1
  have run : (∃ U, FullReply K U) ↔ Thin (Links K) := by
    constructor
    · rintro ⟨_,_,_,_,w,prod,_⟩
      exact (hs_admitted_trial valid w prod).1
    intro thin
    obtain ⟨i,j,b,w,prod⟩ := (hs_name_point c thin p).1.trial
    exact ⟨_,i,j,b,w,prod,rfl⟩
  refine ⟨run,?_⟩
  intro U reply
  have whole := (hs_name_point c (run.mp ⟨U,reply⟩) p).1
  have exactEntry := MatchesAll.same whole reply
  obtain ⟨face,again,mate⟩ := (hs_admitted_transition valid reply).2.2.2 exactEntry
  exact ⟨exactEntry,face,again,fun x y z =>
    (mate x y z).symm.trans ((hs_mates s).1 x y z)⟩

/-- The whole comparison always runs on the occupied rows. Every
    original entry on each face is carried through the same map. -/
theorem hs_admitted_rows (s : rax_solution Q e K L) (pin : DistinctAxis Q e) :
    ∃ (Y : Type) (A : Y → Y → Y → Prop) (F : X → Y → Prop) (i : Y),
      Bridge (Links K) (Links A) F ∧ F e i ∧
      (∀ a b, SameRow (Links A) a b → a=b) ∧
      ir_carry F K A ∧ ir_carry F L (hs_dual A) ∧
      (∃ B, FullReply A B) ∧
      ∀ B, FullReply A B → Agree A B ∧ hs_face B ∧ WholeComparison B ∧
        ∀ x y z, hs_mate B x y z ↔ hs_dual A x y z := by
  obtain ⟨c,p,_⟩ := hs_exact_decode s pin (Links K) (.inl (fun _ _ => Iff.rfl))
  have idx := hs_name_index c (fun a _ => hs_name_axis c p a e)
  obtain ⟨Y,A,F,i,g,de,sep,k,l,⟨f,o,r⟩,whole,point⟩ := hs_name_separate c idx
  have pair := (hs_exact_admission r).mp ((hs_exact_admission_point whole).mpr point)
  obtain ⟨thin,axis⟩ := (hs_name_at pair).mp ⟨f,o,r⟩
  obtain ⟨run,again⟩ := hs_admitted_productive pair axis
  exact ⟨Y,A,F,i,g,de,sep,k,l,run.mpr thin,again⟩

/-- Start at the original relation or at a recorded solution. In the
    reverse direction only the fixed table, its actual trial and the
    choice of decoded relation are read. Neither the geometry nor the
    copy of the recovered datum is used to justify that direction. -/
theorem hs_admitted_record :
    Concise.ContactInput.datum Q ↔
      ∃ e f o K L, pure_record K (pure_record L (
        (Equivalent Q (Links K) ∨ Equivalent Q (Links (hs_mate K))) ∧
        (∀ x y z, hs_rebuild K x y z ↔ K x y z) ∧ Trial K e f o ∧
        (∀ x y z, hs_rebuild L x y z ↔ L x y z) ∧
        (∀ i, hs_unit K i ↔ i=e) ∧ (∀ i, hs_unit L i ↔ i=e) ∧
        (∃ a b, hs_geometry Q e a b K L) ∧
        (∀ R, (Equivalent R (Links K) ∨ Equivalent R (Links L)) →
          Concise.ContactInput.datum R ∧
          ∀ U V, Concise.ContactInput.observe R e U V ↔
            (∀ x y z, U x y z ↔ K x y z) ∧ (∀ x y z, V x y z ↔ L x y z)) ∧
        (∀ U, FullReply K U → Agree K U ∧ hs_face U ∧ WholeComparison U ∧
          ∀ x y z, hs_mate U x y z ↔ L x y z) ∧
        ∀ Z T, pure_chain K L Z T →
          (VerifiedBit K T ↔ Z) ∧ (VerifiedBit L T ↔ Z))) := by
  constructor
  · intro h
    obtain ⟨e,K,L,s,pin⟩ := hs_exact_criterion.mp h
    obtain ⟨f,o,w⟩ := hs_admitted_start s pin
    obtain ⟨first,second⟩ := hs_face_of s
    obtain ⟨one,two⟩ := hs_exact_units s pin
    have t := hs_replace_tables (U := K) s (fun _ _ _ => Iff.rfl) (hs_mates s).1
    exact ⟨e,f,o,K,L,(au_both (rax_solution_iff.mp s)).mpr
      ⟨(hs_input_faces t).mp t,hs_rebuild_kept first,w,hs_rebuild_kept second,
       one,two,hs_report s,fun R side =>
         ⟨(hs_exact_decode s pin R side).2.2,hs_exact_repeat s R side⟩,
       (hs_admitted_productive s pin).2,hs_exact_readback s⟩⟩
  rintro ⟨e,f,o,K,L,proof⟩
  obtain ⟨side,fixed,w,_⟩ := pure_record_read (pure_record_read proof)
  exact hs_admitted_datum.mpr ⟨K,side,fixed,e,f,o,w⟩

/-- Non-vacuity on one and the same carrier. Both the admission test
    and the existence of a productive output are conclusions. -/
theorem hs_admitted_model :
    ∃ (Y : Type) (A B : Y → Y → Y → Prop) (e f o : Y),
      FullReply A B ∧ pure_record A (pure_record (hs_dual A) (
        hs_face A ∧ Trial A e f o ∧ Concise.ContactInput.datum (Links A) ∧
        (∀ i, hs_unit A i ↔ i=e) ∧ (∀ i, hs_unit (hs_dual A) i ↔ i=e) ∧
        (∀ U, FullReply A U → Agree A U ∧ hs_face U ∧ WholeComparison U ∧
          ∀ x y z, hs_mate U x y z ↔ hs_dual A x y z) ∧
        ∀ Z T, pure_chain A (hs_dual A) Z T →
          (VerifiedBit A T ↔ Z) ∧ (VerifiedBit (hs_dual A) T ↔ Z))) := by
  obtain ⟨Y,A,e,f,o,whole,r,_,s,_⟩ := hs_exact_table_example
  obtain ⟨thin,pin⟩ := (hs_name_at s).mp ⟨f,o,r⟩
  obtain ⟨one,two⟩ := hs_exact_units s pin
  obtain ⟨run,all⟩ := hs_admitted_productive s pin
  obtain ⟨B,reply⟩ := run.mpr thin
  exact ⟨Y,A,B,e,f,o,reply,(au_both (rax_solution_iff.mp s)).mpr
    ⟨(hs_face_of s).1,r.1,(hs_exact_admission r).mpr s,one,two,all,hs_exact_readback s⟩⟩

/-- Repeated transverse names can prevent a raw trial from producing
    any answer. All original comparisons are nevertheless recovered
    on the occupied rows, by hs_admitted_rows. -/
theorem hs_admitted_alias :
    ∃ (Y : Type) (A : Y → Y → Y → Prop) (e f o : Y),
      hs_face A ∧ Trial A e f o ∧ ¬ Links A e e ∧
      Concise.ContactInput.datum (Links A) ∧
      (∀ x y z t, A x y z → A x y t → z=t) ∧ ¬ ∃ B, FullReply A B := by
  obtain ⟨Y,A,B,e,s,pin,one,_,bad,_⟩ := hs_name_obstruction
  obtain ⟨f,o,w⟩ := hs_admitted_start s pin
  exact ⟨Y,A,e,f,o,(hs_face_of s).1,w,(hs_face_order s).1,
    hs_exact_criterion.mpr ⟨e,A,B,s,pin⟩,one,fun run =>
      bad ((hs_admitted_productive s pin).1.mp run)⟩

#print axioms hs_admitted_productive
#print axioms hs_admitted_rows
#print axioms hs_admitted_record
#print axioms hs_admitted_model
#print axioms hs_admitted_alias
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
