import RHLocalDirections
import RHLocalEquality

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- No mark or other face is supplied. This equality uses the old
    evaluator, whose definition explicitly requires a marked geometry. -/
theorem local_face_iff :
    hs_face K ↔ (∃ x y z, K x y z) ∧ (∀ x y z, K x y z ↔ hs_rebuild K x y z) := by
  constructor
  · intro face
    obtain ⟨i,a,row⟩ := hs_face_unit face
    exact ⟨⟨a,a,i,row a⟩,fun x y z => (hs_rebuild_kept face x y z).symm⟩
  rintro ⟨⟨x,y,z,h⟩,eq⟩
  obtain ⟨i,b,c,M,D,P,u,coh,w,_⟩ := (eq x y z).mp h
  have s := hs_lengths_solution w
  obtain ⟨left,right⟩ := hs_rebuild_select s u coh
  rcases (hs_input_faces s).mp s with side|side
  · exact (hs_face_of (hs_replace_tables s
      (fun a b c => (eq a b c).trans (left side a b c))
      (fun _ _ _ => Iff.rfl))).1
  exact (hs_face_of (hs_replace_tables s (fun _ _ _ => Iff.rfl)
    (fun a b c => (eq a b c).trans (right side a b c)))).2

/-- At row level a single inhabited fixed table represents the input.
    Distinct names for the same row are permitted throughout. -/
theorem local_rows_iff :
    Concise.ContactInput.rows Q ↔ ∃ A, Equivalent Q (Links A) ∧
      (∃ x y z, A x y z) ∧ (∀ x y z, A x y z ↔ hs_rebuild A x y z) := by
  constructor
  · intro h
    obtain ⟨e,w⟩ := rw_literal.mp h
    obtain ⟨K,L,s⟩ := un_support.mp w
    rcases (hs_input_faces s).mp s with d|d
    · exact ⟨K,d,local_face_iff.mp (hs_face_of s).1⟩
    exact ⟨L,d,local_face_iff.mp (hs_face_of s).2⟩
  rintro ⟨A,d,occ,fixed⟩
  obtain ⟨e,⟨o,f,M,D,P,w⟩,_⟩ := (local_face_iff (K := A)).mpr ⟨occ,fixed⟩
  exact rw_literal.mpr ⟨e,o,f,M,D,P,au_marked d.reverse w⟩

/-- Recover the input on the same face and record every consequence
    of it, including the rule that does the recording. -/
theorem local_row_record (occ : ∃ x y z, K x y z)
    (fixed : ∀ x y z, K x y z ↔ hs_rebuild K x y z) :
    ∃ e U V, (U=K ∨ V=K) ∧ rax_solution (Links K) e U V ∧
      hs_member U V (Concise.ContactInput.rows (Links K) ∧
        (∀ k x, Contact.A (Links K) k x ↔ CalAxis (Contact.Agree (Links K)) k x) ∧
        ∀ Z : Prop, (Concise.ContactInput.rows (Links K) → Z) → hs_member U V Z) := by
  have face := (local_face_iff (K := K)).mpr ⟨occ,fixed⟩
  obtain ⟨e,side⟩ := hs_face_runs.mp face
  have save (U V : X → X → X → Prop) (s : rax_solution (Links K) e U V) :
      hs_member U V (Concise.ContactInput.rows (Links K) ∧
        (∀ k x, Contact.A (Links K) k x ↔ CalAxis (Contact.Agree (Links K)) k x) ∧
        ∀ Z : Prop, (Concise.ContactInput.rows (Links K) → Z) → hs_member U V Z) := by
    have w := (hs_literal_solution.mp s).1
    have rows := rw_literal.mpr ⟨e,w⟩
    obtain ⟨o,f,M,D,P,b⟩ := w
    exact (hs_member_rule s _).mp ⟨rows,fun _ _ => (calibration_axis b).symm,
      fun Z derive => (hs_member_rule s Z).mp (derive rows)⟩
  rcases side with s|s
  · exact ⟨e,_,_,.inl rfl,s,save _ _ s⟩
  exact ⟨e,_,_,.inr rfl,s,save _ _ s⟩

/-- For the named version, read only the joint result. Neither the
    original input nor its recording rule is required in the record. -/
theorem local_named_record (stored : hs_member K L (hs_shared Q e K L)) :
    hs_member K L (Concise.ContactInput.datum Q ∧
      ∀ Z : Prop, (Concise.ContactInput.datum Q → Z) → hs_member K L Z) := by
  obtain ⟨s,pin⟩ := hs_shared_recover (hs_member_read stored)
  have h := hs_exact_criterion.mpr ⟨e,K,L,s,pin⟩
  exact (hs_member_rule s _).mp ⟨h,fun Z derive => (hs_member_rule s Z).mp (derive h)⟩

#print axioms local_face_iff
#print axioms local_rows_iff
#print axioms local_row_record
#print axioms local_named_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
