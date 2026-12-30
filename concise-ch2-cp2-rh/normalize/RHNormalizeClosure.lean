import RHNormalizeCriterion
import RHBasisClosure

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

/-- Read the unmarked law and the local tests on the same returned
    relation, with both directions of point recovery and the second
    application of the comparison. -/
theorem normalize_fold (s : rax_solution Q e K L) :
    hs_member K L (let T := Links L
    ((∀ x y, T x y → T y x) ∧ T e e ∧ Normalizes T ∧
    ∃ f, T f f ∧
    (∀ x, ∃ u v, LocalStep T e f x u ∧ PathTurn T f e x v) ∧
    (∀ k x a u v, T k e → Contact.A T e a → Contact.Agree T k x a →
      LocalStep T e f x u → LocalStep T e f a v → Contact.Agree T k u v)) ∧
    (∀ x k, PointReturn (PointReturn T) x k ↔ PointReturn T x k) ∧
    (∀ k x, Contact.Row T x k ↔ Contact.A T k x ∧ Contact.Agree T k x k) ∧
    (∀ k x t s, T k t → T x s → (Contact.A T k x ↔
      ∃ a v, Contact.A T k v ∧ T k v ∧ KeepsShared T a v ∧
        ContactPath T a v x a ∧ ContactPath T a v a v ∧
        ∀ i, Contact.A T i k ↔ Contact.A T i x)) ∧
    ∀ Z, Z ↔ hs_member K L Z) := by
  have sol : Links L e e ∧ ∃ U V, rax_solution (Links L) e U V :=
    ⟨(hs_face_order s).2,K,L,(hs_both_inputs s).2⟩
  have test := normalize_criterion.mp sol
  have rule := test.2.2.1
  exact (hs_member_rule s _).mp ⟨test,normalize_fixed test.1 rule,normalize_point test.1 rule,
    fun _ _ _ _ => normalize_direction test.1 rule,hs_member_rule s⟩

/-- One selection with the sign and naming conventions shown.
    The frame, algebra and membership statements are conclusions. -/
theorem normalize_select (h : let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    (∀ x y, T x y → T y x) ∧ T e e ∧ Normalizes T ∧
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
      (∃ i o, sgl_frame Q i o (FrameShift Q i) ∧
      (∀ D, pmv_pair Q D D → sgl_row Q i D) ∧
      (∀ x, Origin Q x ↔ x = o) ∧
      ∀ a N, sgl_frame Q i a N → ∀ x u y, N x u → FrameShift Q i x y → SameRow Q u y)) ∧
    hs_member C B (let T := Links B
    ((∀ x y, T x y → T y x) ∧ T e e ∧ Normalizes T ∧
    ∃ f, T f f ∧
    (∀ x, ∃ u v, LocalStep T e f x u ∧ PathTurn T f e x v) ∧
    (∀ k x a u v, T k e → Contact.A T e a → Contact.Agree T k x a →
      LocalStep T e f x u → LocalStep T e f a v → Contact.Agree T k u v)) ∧
    (∀ x k, PointReturn (PointReturn T) x k ↔ PointReturn T x k) ∧
    (∀ k x, Contact.Row T x k ↔ Contact.A T k x ∧ Contact.Agree T k x k) ∧
    (∀ k x t s, T k t → T x s → (Contact.A T k x ↔
      ∃ a v, Contact.A T k v ∧ T k v ∧ KeepsShared T a v ∧
        ContactPath T a v x a ∧ ContactPath T a v a v ∧
        ∀ i, Contact.A T i k ↔ Contact.A T i x)) ∧
    ∀ Z, Z ↔ hs_member C B Z) ∧
    (∀ x y z, B x y z ↔ hs_dual C x y z) ∧
    ∃ o f, hs_member C (hs_dual C)
      (ZonalObject Q e o f C ∧ BasisRecurrence Q e o ∧ BasisAlgebra Q e o C (hs_dual C) ∧
        ∀ Z, Z ↔ hs_member C (hs_dual C) Z) := by
  intro C B
  obtain ⟨sign,names,localTests⟩ := h
  have old := normalize_inputs localTests
  obtain ⟨sol,graphs,add,mul,frame,_⟩ := shared_select (Q:=Q) (e:=e) ⟨sign,names,old⟩
  obtain ⟨_,dual,algebra⟩ := basis_select (Q:=Q) (e:=e) ⟨sign,names,old⟩
  exact ⟨sol,graphs,add,mul,frame,normalize_fold sol,dual,algebra⟩

/-- Independent existence witness. The forward proof takes no
    input from this construction. -/
theorem normalize_exists :
    ∃ (X : Type) (Q : X → X → Prop) (e : X),
      rax_solution Q e (PathCompact Q e) (PathPartner Q e) ∧
      (let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    (∀ x y, T x y → T y x) ∧ T e e ∧ Normalizes T ∧
    ∃ f, T f f ∧
    (∀ x, ∃ u v, LocalStep T e f x u ∧ PathTurn T f e x v) ∧
    (∀ k x a u v, T k e → Contact.A T e a → Contact.Agree T k x a →
      LocalStep T e f x u → LocalStep T e f a v → Contact.Agree T k u v)) := by
  obtain ⟨X,Q,d⟩ := hs_direct_datum
  obtain ⟨e,h⟩ := normalize_datum.mp d
  exact ⟨X,Q,e,(normalize_select h).1,h⟩

#print axioms normalize_fold
#print axioms normalize_select
#print axioms normalize_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
