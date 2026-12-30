import RHInwardDatum
import RHInwardFour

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
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Recover the actual input tests from the relation of the second
    table of any solution. Record them and the motion implication
    together with the rule used to record them. -/
theorem inward_fold (s : rax_solution Q e K L) :
    hs_member K L (let T := Links L
    ((∀ x y, T x y → T y x) ∧ T e e ∧
    (∀ x, Contact.A T e x → ReachesUnit T e x) ∧
    (∀ k x t o, T k t → Contact.A T k x → (∀ i, ¬ T o i) →
      PathMatch T e k x k o → ∀ i, ¬ T x i) ∧
    ∃ f, T f f ∧
    (∀ x, ∃ u v, LocalStep T e f x u ∧ PathTurn T f e x v) ∧
    (∀ k x a u v, T k e → Contact.A T e a → Contact.Agree T k x a →
      LocalStep T e f x u → LocalStep T e f a v → Contact.Agree T k u v)) ∧
    (∀ a b, SendsContacts T e a b ↔ PathReturn T e a b) ∧
    (∀ H G : X → X → Prop, (∀ x, ∃ u, H x u) →
        (∀ x, ∃ u, G x u) →
        (∀ x u k, H x u → Contact.A T k x → Contact.A T k u) →
        (∀ x u k, G x u → Contact.A T k x → Contact.A T k u) →
        (∀ x y u v, H x u → G y v → T x y → T u v) →
      ∃ a b, H e a ∧ G e b ∧ PathReturn T e a b ∧
    (∀ x y, ContactPath T e a x y ↔ ∃ u, H x u ∧ Contact.Row T u y) ∧
    (∀ x y, ContactPath T e b x y ↔ ∃ u, G x u ∧ Contact.Row T u y) ∧
    (∀ x y u v, H x u → G y v → (T x y ↔ T u v))) ∧
    (∀ Z, Z ↔ hs_member K L Z)) := by
  let T := Links L
  have test := inward_criterion.mp ⟨(hs_face_order s).2,K,L,(hs_both_inputs s).2⟩
  refine (hs_member_rule s _).mp ⟨test,?_,?_,hs_member_rule s⟩
  · exact fun _ _ => inward_every test.1 test.2.1 test.2.2.1
  obtain ⟨sym,loop,reach,detect,f,ff,each,_⟩ := test
  have total (x : X) : ∃ u, LocalStep T e f x u := by
    obtain ⟨u,_,xu,_⟩ := each x
    exact ⟨u,xu⟩
  obtain ⟨_,_,_,ej⟩ := each e
  have off := inward_off sym loop ff ((inward_axis sym loop).mp reach) detect total ej
  exact fun _ _ => inward_motion sym loop reach off

/-- Selection uses only the reduced tests. The recovered pair also
    reproduces the reduced tests on its own positive presentation. -/
theorem inward_select (h : let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    (∀ x y, T x y → T y x) ∧ T e e ∧
    (∀ x, Contact.A T e x → ReachesUnit T e x) ∧
    (∀ k x t o, T k t → Contact.A T k x → (∀ i, ¬ T o i) →
      PathMatch T e k x k o → ∀ i, ¬ T x i) ∧
    ∃ f, T f f ∧
    (∀ x, ∃ u v, LocalStep T e f x u ∧ PathTurn T f e x v) ∧
    (∀ k x a u v, T k e → Contact.A T e a → Contact.Agree T k x a →
      LocalStep T e f x u → LocalStep T e f a v → Contact.Agree T k u v)) :
    let C := PathCompact Q e
    let B := PathPartner Q e
    rax_solution Q e C B ∧
    (∀ U V, Concise.ContactInput.observe Q e U V ↔
      (∀ x y z, U x y z ↔ C x y z) ∧ (∀ x y z, V x y z ↔ B x y z)) ∧
    (∀ x y z, PathSum Q e x y z ↔ IntrinsicSum Q x y z) ∧
    (∃ o, Origin Q o ∧
      (∀ x y z, PathMul Q e x y z ↔ am_mul Q e o x y z) ∧
      (∀ x y z, PathValue Q e x y z ↔ ap_value Q e o x y z)) ∧
    hs_member C B (Concise.ContactInput.datum Q ∧
      (∀ x y z, C x y z ↔ PathCompact (Links C) e x y z) ∧
      (∀ x y z, B x y z ↔ PathPartner (Links C) e x y z) ∧
      (∀ x y z, C x y z ↔ PathCompact (Links B) e x y z) ∧
      (∀ x y z, B x y z ↔ PathPartner (Links B) e x y z) ∧
      (∀ Z, Z ↔ hs_member C B Z)) ∧
    hs_member C B (let T := Links B
    ((∀ x y, T x y → T y x) ∧ T e e ∧
    (∀ x, Contact.A T e x → ReachesUnit T e x) ∧
    (∀ k x t o, T k t → Contact.A T k x → (∀ i, ¬ T o i) →
      PathMatch T e k x k o → ∀ i, ¬ T x i) ∧
    ∃ f, T f f ∧
    (∀ x, ∃ u v, LocalStep T e f x u ∧ PathTurn T f e x v) ∧
    (∀ k x a u v, T k e → Contact.A T e a → Contact.Agree T k x a →
      LocalStep T e f x u → LocalStep T e f a v → Contact.Agree T k u v)) ∧
    (∀ a b, SendsContacts T e a b ↔ PathReturn T e a b) ∧
    (∀ H G : X → X → Prop, (∀ x, ∃ u, H x u) →
        (∀ x, ∃ u, G x u) →
        (∀ x u k, H x u → Contact.A T k x → Contact.A T k u) →
        (∀ x u k, G x u → Contact.A T k x → Contact.A T k u) →
        (∀ x y u v, H x u → G y v → T x y → T u v) →
      ∃ a b, H e a ∧ G e b ∧ PathReturn T e a b ∧
    (∀ x y, ContactPath T e a x y ↔ ∃ u, H x u ∧ Contact.Row T u y) ∧
    (∀ x y, ContactPath T e b x y ↔ ∃ u, G x u ∧ Contact.Row T u y) ∧
    (∀ x y u v, H x u → G y v → (T x y ↔ T u v))) ∧
    (∀ Z, Z ↔ hs_member C B Z)) := by
  intro C B
  obtain ⟨sol,eq,sum,mul,record⟩ := incidence_select (Q:=Q) (e:=e)
    (incidence_mark.mp (inward_mark.mpr h))
  exact ⟨sol,eq,sum,mul,record,inward_fold sol⟩

/-- A model with no free carrier, field, relation or proof argument. -/
theorem inward_exists :
    ∃ (X : Type) (Q : X → X → Prop) (e : X),
      rax_solution Q e (PathCompact Q e) (PathPartner Q e) ∧
      (let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    (∀ x y, T x y → T y x) ∧ T e e ∧
    (∀ x, Contact.A T e x → ReachesUnit T e x) ∧
    (∀ k x t o, T k t → Contact.A T k x → (∀ i, ¬ T o i) →
      PathMatch T e k x k o → ∀ i, ¬ T x i) ∧
    ∃ f, T f f ∧
    (∀ x, ∃ u v, LocalStep T e f x u ∧ PathTurn T f e x v) ∧
    (∀ k x a u v, T k e → Contact.A T e a → Contact.Agree T k x a →
      LocalStep T e f x u → LocalStep T e f a v → Contact.Agree T k u v)) := by
  obtain ⟨X,Q,h⟩ := hs_direct_datum
  obtain ⟨e,tests⟩ := inward_datum.mp h
  exact ⟨X,Q,e,(inward_select tests).1,tests⟩

#print axioms inward_fold
#print axioms inward_select
#print axioms inward_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
