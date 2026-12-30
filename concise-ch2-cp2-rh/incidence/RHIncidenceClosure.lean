import RHIncidenceEquation
import RHRecoveryClosure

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

/-- Evaluate the point formulas on either of their own recovered
    relations. Both complete tables return entry by entry. -/
theorem incidence_repeat (s : rax_solution Q e K L) :
    let C := PathCompact Q e
    let B := PathPartner Q e
    (∀ x y z, C x y z ↔ PathCompact (Links C) e x y z) ∧
    (∀ x y z, B x y z ↔ PathPartner (Links C) e x y z) ∧
    (∀ x y z, C x y z ↔ PathCompact (Links B) e x y z) ∧
    (∀ x y z, B x y z ↔ PathPartner (Links B) e x y z) := by
  intro C B
  obtain ⟨left,right⟩ := hs_both_inputs (incidence_equation s).1
  exact ⟨(incidence_equation left).2.2.1,(incidence_equation left).2.2.2,
    (incidence_equation right).2.2⟩

/-- Starting with the point tests, derive the arithmetic, both
    observations, and readback of the original input at the same mark.
    No scalar, operation table, frame or motion is a parameter of h. -/
theorem incidence_select (h : let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    (∀ k x, Contact.Row T x k ↔ Contact.A T k x ∧ Contact.Agree T k x k) ∧
    (∀ x y, T x y → T y x) ∧ T e e ∧ (∀ x, Contact.A T e x ↔ PathAxis T e x) ∧
    ∃ f, T f f ∧ (∀ x, Contact.A T f x ↔ PathAxis T f x) ∧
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
      (∀ Z, Z ↔ hs_member C B Z)) := by
  intro C B
  obtain ⟨K,L,s,pin⟩ := incidence_mark.mpr h
  obtain ⟨o,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨sol,eq,_⟩ := incidence_equation s
  obtain ⟨a,b,c,d⟩ := incidence_repeat s
  exact ⟨sol,eq,fun _ _ _ => incidence_sum w,⟨o,ra_origin w,fun _ _ _ => incidence_mul w,
    fun _ _ _ => incidence_value w⟩,(hs_member_rule sol _).mp
    ⟨hs_exact_criterion.mpr ⟨e,K,L,s,pin⟩,a,b,c,d,hs_member_rule sol⟩⟩

/-- The constructed model satisfies all the point comparisons.
    At its mark both formula graphs themselves solve the problem. -/
theorem incidence_exists :
    ∃ (X : Type) (Q : X → X → Prop) (e : X),
      rax_solution Q e (PathCompact Q e) (PathPartner Q e) ∧
      (let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    (∀ k x, Contact.Row T x k ↔ Contact.A T k x ∧ Contact.Agree T k x k) ∧
    (∀ x y, T x y → T y x) ∧ T e e ∧ (∀ x, Contact.A T e x ↔ PathAxis T e x) ∧
    ∃ f, T f f ∧ (∀ x, Contact.A T f x ↔ PathAxis T f x) ∧
    (∀ x, ∃ u v, LocalStep T e f x u ∧ PathTurn T f e x v) ∧
    (∀ k x a u v, T k e → Contact.A T e a → Contact.Agree T k x a →
      LocalStep T e f x u → LocalStep T e f a v → Contact.Agree T k u v)) := by
  obtain ⟨X,Q,h⟩ := hs_direct_datum
  obtain ⟨e,tests⟩ := incidence_datum.mp h
  exact ⟨X,Q,e,(incidence_select tests).1,tests⟩

#print axioms incidence_repeat
#print axioms incidence_select
#print axioms incidence_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
