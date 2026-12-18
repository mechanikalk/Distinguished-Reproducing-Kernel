import RHProbeCriterion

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


/-- The partner recovers the input conditions and full comparison
    preservation for every live change keeping shared contacts. -/
theorem probe_fold (s : rax_solution Q e K L) :
    hs_member K L (let T := Links L
    (T e e ∧ (∃ x y, ¬ T x y) ∧
    (∀ k t x, T k t → ∃ v, ReturnedCell T k x v) ∧
    (∀ x y, ∃ k t, T k t ∧ Contact.Agree T k x y ∧
      ∀ f i j r, (∀ b, Contact.A T k b → ¬ T f b) →
        (∀ b, Contact.A T k b → ¬ T i b) → ReturnedCell T f i j →
        T r k → Contact.Agree T r i j) ∧
    ∀ f d, (∀ t, Contact.A T e t → ¬ T f t) → T d e → T d f →
    ∀ k a b z u v, T k e → CrossReading T e f k a b z →
      CrossReading T e f d e a u → (CrossReading T e f k u b v ↔ CrossReading T e f d e z v)) ∧
    (∀ a v, (∃ t, T a t) → KeepsShared T a v → ExactChange T a v) ∧
    (∀ x k, PointReturn (PointReturn T) x k ↔ PointReturn T x k) ∧
    (∀ k t x, T k t → (Contact.A T k x ↔ Origin T x ∨
      ∃ H G i, sc_pair T H G ∧ H k i ∧ H i x)) ∧
    ∀ Z, Z ↔ hs_member K L Z) := by
  have h := probe_needed (Q:=Links L) (e:=e)
    ⟨(hs_face_order s).2,K,L,(hs_both_inputs s).2⟩
  obtain ⟨r,comm,_⟩ := (exact_cells h.1).mp h.2.2.1
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  exact (hs_member_rule s _).mp ⟨h,fun _ _ live => live.elim (fun _ hit => exact_upgrade sym p comm hit),
    normalize_fixed sym p,fun _ _ _ kt => echo_orbit sym p kt _,
    hs_member_rule s⟩

/-- Selection from the new point tests. The forward construction
    goes through probe_inputs before either table is available. -/
theorem probe_select (h : let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    T e e ∧ (∃ x y, ¬ T x y) ∧
    (∀ k t x, T k t → ∃ v, ReturnedCell T k x v) ∧
    (∀ x y, ∃ k t, T k t ∧ Contact.Agree T k x y ∧
      ∀ f i j r, (∀ b, Contact.A T k b → ¬ T f b) →
        (∀ b, Contact.A T k b → ¬ T i b) → ReturnedCell T f i j →
        T r k → Contact.Agree T r i j) ∧
    ∀ f d, (∀ t, Contact.A T e t → ¬ T f t) → T d e → T d f →
    ∀ k a b z u v, T k e → CrossReading T e f k a b z →
      CrossReading T e f d e a u → (CrossReading T e f k u b v ↔ CrossReading T e f d e z v)) :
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
    (T e e ∧ (∃ x y, ¬ T x y) ∧
    (∀ k t x, T k t → ∃ v, ReturnedCell T k x v) ∧
    (∀ x y, ∃ k t, T k t ∧ Contact.Agree T k x y ∧
      ∀ f i j r, (∀ b, Contact.A T k b → ¬ T f b) →
        (∀ b, Contact.A T k b → ¬ T i b) → ReturnedCell T f i j →
        T r k → Contact.Agree T r i j) ∧
    ∀ f d, (∀ t, Contact.A T e t → ¬ T f t) → T d e → T d f →
    ∀ k a b z u v, T k e → CrossReading T e f k a b z →
      CrossReading T e f d e a u → (CrossReading T e f k u b v ↔ CrossReading T e f d e z v)) ∧
    (∀ a v, (∃ t, T a t) → KeepsShared T a v → ExactChange T a v) ∧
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
    normalize_select (Q:=Q) (e:=e) ⟨sign,names,probe_inputs test⟩
  exact ⟨sol,graphs,add,mul,frame,probe_fold sol,dual,algebra⟩

theorem probe_exists :
    ∃ (X : Type) (Q : X → X → Prop) (e : X),
      rax_solution Q e (PathCompact Q e) (PathPartner Q e) ∧
      (let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    T e e ∧ (∃ x y, ¬ T x y) ∧
    (∀ k t x, T k t → ∃ v, ReturnedCell T k x v) ∧
    (∀ x y, ∃ k t, T k t ∧ Contact.Agree T k x y ∧
      ∀ f i j r, (∀ b, Contact.A T k b → ¬ T f b) →
        (∀ b, Contact.A T k b → ¬ T i b) → ReturnedCell T f i j →
        T r k → Contact.Agree T r i j) ∧
    ∀ f d, (∀ t, Contact.A T e t → ¬ T f t) → T d e → T d f →
    ∀ k a b z u v, T k e → CrossReading T e f k a b z →
      CrossReading T e f d e a u → (CrossReading T e f k u b v ↔ CrossReading T e f d e z v)) := by
  obtain ⟨X,Q,d⟩ := hs_direct_datum
  obtain ⟨e,h⟩ := probe_datum.mp d
  exact ⟨X,Q,e,(probe_select h).1,h⟩

#print axioms probe_fold
#print axioms probe_select
#print axioms probe_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
