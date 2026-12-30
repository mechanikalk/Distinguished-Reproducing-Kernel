import RHDiagCriterion
import RHNormalizeClosure
import RHDiagSum

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- The partner itself supplies the premises, including the two
    constructive search answers and the two reading laws. -/
theorem diag_fold (s : rax_solution Q e K L) :
    hs_member K L (let T := Links L
    ((∀ k x, T k x ↔ EchoContact T k x) ∧ T e e ∧
    (∀ k x, (∃ t, Contact.A T k t ∧ T x t) ∨ ∀ t, Contact.A T k t → ¬ T x t) ∧
    (∀ a b, ¬ Contact.A T a b → ∃ t, T a t ∧ T b t) ∧
    (∀ a b u v, ContactPath T e a e a → ContactPath T e b e b →
      ContactPath T e a b u → ContactPath T e b a v → Contact.Row T u v) ∧
    ∃ f o d c, T f f ∧ (∀ t, ¬ T o t) ∧ (∀ b, Contact.A T f b → ¬ T e b) ∧
    (∀ i j, Contact.Agree T e i j → Contact.Agree T f i j → Contact.Row T i j) ∧
    T d e ∧ T d f ∧ T c e ∧ (∀ t, Contact.A T d t → ¬ T c t) ∧
    (∀ k a b, T k e → CrossReading T e f k e a b → CrossReading T e f d e a b) ∧
    (∀ a b z u v, CrossReading T e f d a b z → CrossReading T e f d e a u →
      CrossReading T e f d e z v → CrossReading T e f d u b v)) ∧
    (∀ x k, PointReturn (PointReturn T) x k ↔ PointReturn T x k) ∧
    (∀ k t x, T k t → (Contact.A T k x ↔ Origin T x ∨
      ∃ H G i, sc_pair T H G ∧ H k i ∧ H i x)) ∧
    ∀ Z, Z ↔ hs_member K L Z) := by
  have h := diag_needed (Q:=Links L) (e:=e)
    ⟨(hs_face_order s).2,K,L,(hs_both_inputs s).2⟩
  obtain ⟨sym,p⟩ := echo_contact.mpr h.1
  exact (hs_member_rule s _).mp ⟨h,normalize_fixed sym p,fun _ _ _ kt => echo_orbit sym p kt _,
    hs_member_rule s⟩

/-- Selection from the new point tests. The forward construction
    goes through diag_inputs before either table is available. -/
theorem diag_select (h : let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    (∀ k x, T k x ↔ EchoContact T k x) ∧ T e e ∧
    (∀ k x, (∃ t, Contact.A T k t ∧ T x t) ∨ ∀ t, Contact.A T k t → ¬ T x t) ∧
    (∀ a b, ¬ Contact.A T a b → ∃ t, T a t ∧ T b t) ∧
    (∀ a b u v, ContactPath T e a e a → ContactPath T e b e b →
      ContactPath T e a b u → ContactPath T e b a v → Contact.Row T u v) ∧
    ∃ f o d c, T f f ∧ (∀ t, ¬ T o t) ∧ (∀ b, Contact.A T f b → ¬ T e b) ∧
    (∀ i j, Contact.Agree T e i j → Contact.Agree T f i j → Contact.Row T i j) ∧
    T d e ∧ T d f ∧ T c e ∧ (∀ t, Contact.A T d t → ¬ T c t) ∧
    (∀ k a b, T k e → CrossReading T e f k e a b → CrossReading T e f d e a b) ∧
    (∀ a b z u v, CrossReading T e f d a b z → CrossReading T e f d e a u →
      CrossReading T e f d e z v → CrossReading T e f d u b v)) :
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
    ((∀ k x, T k x ↔ EchoContact T k x) ∧ T e e ∧
    (∀ k x, (∃ t, Contact.A T k t ∧ T x t) ∨ ∀ t, Contact.A T k t → ¬ T x t) ∧
    (∀ a b, ¬ Contact.A T a b → ∃ t, T a t ∧ T b t) ∧
    (∀ a b u v, ContactPath T e a e a → ContactPath T e b e b →
      ContactPath T e a b u → ContactPath T e b a v → Contact.Row T u v) ∧
    ∃ f o d c, T f f ∧ (∀ t, ¬ T o t) ∧ (∀ b, Contact.A T f b → ¬ T e b) ∧
    (∀ i j, Contact.Agree T e i j → Contact.Agree T f i j → Contact.Row T i j) ∧
    T d e ∧ T d f ∧ T c e ∧ (∀ t, Contact.A T d t → ¬ T c t) ∧
    (∀ k a b, T k e → CrossReading T e f k e a b → CrossReading T e f d e a b) ∧
    (∀ a b z u v, CrossReading T e f d a b z → CrossReading T e f d e a u →
      CrossReading T e f d e z v → CrossReading T e f d u b v)) ∧
    (∀ x k, PointReturn (PointReturn T) x k ↔ PointReturn T x k) ∧
    (∀ k t x, T k t → (Contact.A T k x ↔ Origin T x ∨
      ∃ H G i, sc_pair T H G ∧ H k i ∧ H i x)) ∧
    ∀ Z, Z ↔ hs_member C B Z) ∧
    (∀ x y z, B x y z ↔ hs_dual C x y z) ∧
    ∃ o f, hs_member C (hs_dual C)
      (ZonalObject Q e o f C ∧ BasisRecurrence Q e o ∧ BasisAlgebra Q e o C (hs_dual C) ∧
        ∀ Z, Z ↔ hs_member C (hs_dual C) Z) := by
  intro C B
  obtain ⟨sign,names,test⟩ := h
  obtain ⟨sol,graphs,add,mul,frame,_,dual,algebra⟩ :=
    normalize_select (Q:=Q) (e:=e) ⟨sign,names,diag_inputs test⟩
  exact ⟨sol,graphs,add,mul,frame,diag_fold sol,dual,algebra⟩

theorem diag_exists :
    ∃ (X : Type) (Q : X → X → Prop) (e : X),
      rax_solution Q e (PathCompact Q e) (PathPartner Q e) ∧
      (let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    (∀ k x, T k x ↔ EchoContact T k x) ∧ T e e ∧
    (∀ k x, (∃ t, Contact.A T k t ∧ T x t) ∨ ∀ t, Contact.A T k t → ¬ T x t) ∧
    (∀ a b, ¬ Contact.A T a b → ∃ t, T a t ∧ T b t) ∧
    (∀ a b u v, ContactPath T e a e a → ContactPath T e b e b →
      ContactPath T e a b u → ContactPath T e b a v → Contact.Row T u v) ∧
    ∃ f o d c, T f f ∧ (∀ t, ¬ T o t) ∧ (∀ b, Contact.A T f b → ¬ T e b) ∧
    (∀ i j, Contact.Agree T e i j → Contact.Agree T f i j → Contact.Row T i j) ∧
    T d e ∧ T d f ∧ T c e ∧ (∀ t, Contact.A T d t → ¬ T c t) ∧
    (∀ k a b, T k e → CrossReading T e f k e a b → CrossReading T e f d e a b) ∧
    (∀ a b z u v, CrossReading T e f d a b z → CrossReading T e f d e a u →
      CrossReading T e f d e z v → CrossReading T e f d u b v)) := by
  obtain ⟨X,Q,d⟩ := hs_direct_datum
  obtain ⟨e,h⟩ := diag_datum.mp d
  exact ⟨X,Q,e,(diag_select h).1,h⟩

#print axioms diag_fold
#print axioms diag_select
#print axioms diag_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
