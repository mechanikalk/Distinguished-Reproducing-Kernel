import RHSharedFour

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

/-- The link relation of the second table satisfies the same
    normalized input. The column construction and full point law
    are recorded alongside the rule used to record them. -/
theorem shared_fold (s : rax_solution Q e K L) :
    hs_member K L (let T := Links L
    ((∀ x y, T x y → T y x) ∧ T e e ∧
    (∀ x, Contact.A T e x → SharedReturn T e x) ∧
    (∀ k x, T k e → (Contact.Row T x k ↔ Contact.A T k x ∧ Contact.Agree T k x k)) ∧
    ∃ f, T f f ∧
    (∀ x, Contact.A T f x →
      (∀ a i, ContactPath T e a e a → ContactPath T e a f i → ¬ T i x) → ∀ i, ¬ T x i) ∧
    (∀ x, ∃ u v, LocalStep T e f x u ∧ PathTurn T f e x v) ∧
    (∀ k x a u v, T k e → Contact.A T e a → Contact.Agree T k x a →
      LocalStep T e f x u → LocalStep T e f a v → Contact.Agree T k u v)) ∧
    (∀ a, KeepsShared T e a →
      Contact.Paired T (ContactPath T e a) (SharedColumn T e a) ∧
      ∀ t s, SharedColumn T e a t s ↔
        ∀ x u, ContactPath T e a x u → (T x t ↔ T u s)) ∧
    (∀ k x, Contact.Row T x k ↔ Contact.A T k x ∧ Contact.Agree T k x k) ∧
    ∀ Z, Z ↔ hs_member K L Z) := by
  have sol : Links L e e ∧ ∃ U V, rax_solution (Links L) e U V :=
    ⟨(hs_face_order s).2,K,L,(hs_both_inputs s).2⟩
  have test := shared_criterion.mp sol
  exact (hs_member_rule s _).mp ⟨test,fun _ => shared_every test.1 test.2.1 test.2.2.1,
    (cancel_criterion.mp sol).1,hs_member_rule s⟩

/-- The frame, simultaneous motion law and both named kernel graphs
    follow from the same point tests. All are recorded at the solution. -/
theorem shared_select (h : let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    (∀ x y, T x y → T y x) ∧ T e e ∧
    (∀ x, Contact.A T e x → SharedReturn T e x) ∧
    (∀ k x, T k e → (Contact.Row T x k ↔ Contact.A T k x ∧ Contact.Agree T k x k)) ∧
    ∃ f, T f f ∧
    (∀ x, Contact.A T f x →
      (∀ a i, ContactPath T e a e a → ContactPath T e a f i → ¬ T i x) → ∀ i, ¬ T x i) ∧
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
    ((∀ x y, T x y → T y x) ∧ T e e ∧
    (∀ x, Contact.A T e x → SharedReturn T e x) ∧
    (∀ k x, T k e → (Contact.Row T x k ↔ Contact.A T k x ∧ Contact.Agree T k x k)) ∧
    ∃ f, T f f ∧
    (∀ x, Contact.A T f x →
      (∀ a i, ContactPath T e a e a → ContactPath T e a f i → ¬ T i x) → ∀ i, ¬ T x i) ∧
    (∀ x, ∃ u v, LocalStep T e f x u ∧ PathTurn T f e x v) ∧
    (∀ k x a u v, T k e → Contact.A T e a → Contact.Agree T k x a →
      LocalStep T e f x u → LocalStep T e f a v → Contact.Agree T k u v)) ∧
    (∀ a, KeepsShared T e a →
      Contact.Paired T (ContactPath T e a) (SharedColumn T e a) ∧
      ∀ t s, SharedColumn T e a t s ↔
        ∀ x u, ContactPath T e a x u → (T x t ↔ T u s)) ∧
    (∀ k x, Contact.Row T x k ↔ Contact.A T k x ∧ Contact.Agree T k x k) ∧
    ∀ Z, Z ↔ hs_member C B Z) := by
  intro C B
  obtain ⟨sol,eq,sum,mul,_⟩ := incidence_select (Q:=Q) (e:=e)
    (incidence_mark.mp (shared_mark.mpr h))
  exact ⟨sol,eq,sum,mul,(hs_member_rule sol _).mp
    ⟨(shared_datum (Q:=Q)).mpr ⟨e,h⟩,shared_recover_frame h⟩,shared_fold sol⟩

/-- The separate constructed model satisfies this exact criterion. -/
theorem shared_exists :
    ∃ (X : Type) (Q : X → X → Prop) (e : X),
      rax_solution Q e (PathCompact Q e) (PathPartner Q e) ∧
      (let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    (∀ x y, T x y → T y x) ∧ T e e ∧
    (∀ x, Contact.A T e x → SharedReturn T e x) ∧
    (∀ k x, T k e → (Contact.Row T x k ↔ Contact.A T k x ∧ Contact.Agree T k x k)) ∧
    ∃ f, T f f ∧
    (∀ x, Contact.A T f x →
      (∀ a i, ContactPath T e a e a → ContactPath T e a f i → ¬ T i x) → ∀ i, ¬ T x i) ∧
    (∀ x, ∃ u v, LocalStep T e f x u ∧ PathTurn T f e x v) ∧
    (∀ k x a u v, T k e → Contact.A T e a → Contact.Agree T k x a →
      LocalStep T e f x u → LocalStep T e f a v → Contact.Agree T k u v)) := by
  obtain ⟨X,Q,h⟩ := hs_direct_datum
  obtain ⟨e,tests⟩ := shared_datum.mp h
  exact ⟨X,Q,e,(shared_select tests).1,tests⟩

#print axioms shared_fold
#print axioms shared_select
#print axioms shared_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
