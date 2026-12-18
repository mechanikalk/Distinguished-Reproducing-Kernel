import RHRepeatPartition
import RHRepeatFree
import RHRepeatNine
import RHCalibrationClosure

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


/-- A list of conclusions for recording, separate from the input relation. -/
def RepeatResults (e : X) (K L : X → X → X → Prop) :=
  Contact.Reproduce (Links L) e ∧ Contact.Return K L ∧
  (∀ U, U=K ∨ U=L →
    (∀ x y z, RecoverFirst U x y z ↔ K x y z) ∧
    (∀ x y z, RecoverSecond U x y z ↔ L x y z)) ∧
  ∀ n : Nat,
    (∀ x, Contact.Stage K L n x ↔ Contact.Stage L K n x) ∧
    (∀ x, Contact.Stage K L n x → Contact.Stage K L (Nat.succ n) x) ∧
    (∃ x, Contact.Stage K L (Nat.succ n) x ∧
      (∀ y, Contact.Stage K L n y → ¬ Contact.Row (Links L) x y) ∧
      ∃ p q, K p e x ∧ L q e x) ∧
    (∀ x y, Contact.Stage K L n x → Contact.Stage K L n y →
      ∃ p u v, K p e u ∧ K e p v ∧ Contact.Stage K L (Nat.succ n) u ∧
        Contact.Stage K L (Nat.succ n) v ∧ hs_match K L x y u v) ∧
    (∀ u, Contact.Stage K L (Nat.succ n) u ↔
      ∃ x y v, Contact.Stage K L n x ∧ Contact.Stage K L n y ∧
        Contact.Opposite K L u v ∧ Contact.Echo K x y u v ∧ Contact.Echo L x y u v) ∧
    (∀ a, Contact.Stage K L n a →
      ∃ x y, ¬ Contact.Row (Links L) x y ∧ ∀ u,
        (∃ v, Contact.Opposite K L u v ∧ hs_match K L a e u v) ↔
          Contact.Row (Links L) x u ∨ Contact.Row (Links L) y u) ∧
    (∀ u, Contact.Stage K L (Nat.succ n) u ↔
      ∃ a v, Contact.Stage K L n a ∧ Contact.Opposite K L u v ∧ hs_match K L a e u v) ∧
    ∀ a b u v i j, Contact.Stage K L n a → Contact.Stage K L n b →
      Contact.Opposite K L u i → hs_match K L a e u i →
      Contact.Opposite K L v j → hs_match K L b e v j →
      Contact.Row (Links L) u v → Contact.Row (Links L) a b

theorem repeat_record (s : rax_solution Q e K L) :
    hs_member K L (RepeatResults e K L) := by
  have pos := (hs_both_inputs s).2
  have loop := (hs_face_order s).2
  apply (hs_member_rule s _).mp
  refine ⟨((repeat_support loop).mp ⟨K,L,pos⟩).1,repeat_return s,
    fun _ side => calibration_one s side,?_⟩
  intro n
  obtain ⟨l,r⟩ := repeat_stages pos loop n
  obtain ⟨keep,new⟩ := repeat_strict pos loop n
  exact ⟨fun x => (l x).trans (r x).symm,keep,new,fun _ _ => repeat_all pos loop n,
    fun _ => repeat_free s n,fun _ => repeat_children pos loop n,repeat_partition pos loop n⟩

/-- For a specified input, show exactly what is needed to recover the
    geometry together with these results. -/
theorem repeat_recover (loop : Q e e) :
    (∃ K L, rax_solution Q e K L ∧ hs_member K L (RepeatResults e K L)) ↔
      Contact.Reproduce Q e ∧ ∃ o f R N, hs_frame_base Q e o f R N := by
  constructor
  · rintro ⟨K,L,s,_⟩
    exact (repeat_support loop).mp ⟨K,L,s⟩
  intro h
  obtain ⟨K,L,s⟩ := (repeat_support loop).mpr h
  exact ⟨K,L,s,repeat_record s⟩

/-- Closed existence uses the previously constructed instance. -/
theorem repeat_model :
    ∃ (X : Type) (e : X) (K L : X → X → X → Prop),
      rax_solution (Links L) e K L ∧ hs_member K L (RepeatResults e K L) := by
  obtain ⟨X,_,e,K,L,s,_⟩ := calibration_model
  exact ⟨X,e,K,L,(hs_both_inputs s).2,repeat_record s⟩

#print axioms RepeatResults
#print axioms repeat_record
#print axioms repeat_recover
#print axioms repeat_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
