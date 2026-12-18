import RHFinishCriterion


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


theorem finish_fold (s : rax_solution Q e K L) :
    hs_member K L (let T := Links L
    ((∀ x y, ∃ p q u v, RawRead T e p q u ∧ RawRead T e q p v ∧
      (T y x ↔ RawRead T e v u e) ∧
      ∀ a, (Contact.A T e a ∧ Contact.Match T x y e a) ↔ RawRead T e v u a) ∧
    (∀ x k, PointReturn (PointReturn T) x k ↔ PointReturn T x k) ∧
    (∀ k x i, T e k → T x i → (∀ t, Contact.A T k t → ¬ T x t) →
      ∀ t, Contact.A T x t → ¬ T k t) ∧
    (∀ a b x y z, RawRead T e a e x → RawRead T e b e y →
      (RawRead T e a y z ↔ RawRead T e b x z)) ∧
    (∃ x y i j, T x i ∧ T y j ∧ ¬ ∃ t, T x t ∧ T y t) ∧
    (∀ x y, ∃ k t, T k t ∧ Contact.Agree T k x y) ∧
    ∀ f d, (∀ t, Contact.A T e t → ¬ T f t) → T d e → T d f →
    ∀ k x y p q t s, T k e → T p e → T q e → Contact.A T f t → Contact.A T f s →
      Contact.Agree T f x y → Contact.Agree T f p t → Contact.Agree T f q s →
      Contact.Match T d t e x → Contact.Match T d p e y → Contact.Match T d s k x →
      Contact.Match T k y d q) ∧
    (∀ a v, (∃ t, T a t) → KeepsShared T a v → ExactChange T a v) ∧
    (∀ x k, PointReturn (PointReturn T) x k ↔ PointReturn T x k) ∧
    (∀ k t x, T k t → (Contact.A T k x ↔ Origin T x ∨
      ∃ H G i, sc_pair T H G ∧ H k i ∧ H i x)) ∧
    ∀ Z, Z ↔ hs_member K L Z) := by
  have h := finish_necessary (Q:=Links L) (e:=e)
    ⟨(hs_face_order s).2,K,L,(hs_both_inputs s).2⟩
  have old := finish_supply h
  obtain ⟨r,comm,_⟩ := (exact_cells (pivot_supply (weave_supply (reread_supply old))).1).mp (sample_supply (report_supply (reach_supply (pivot_supply (weave_supply (reread_supply old)))))).2.2.1
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  exact (hs_member_rule s _).mp ⟨h,fun _ _ live => live.elim (fun _ hit => exact_upgrade sym p comm hit),
    normalize_fixed sym p,fun _ _ _ kt => echo_orbit sym p kt _,
    hs_member_rule s⟩

/-- Selection using only comparison of completed cells for composition. The forward construction
    goes through finish_inputs before either table is available. -/
theorem finish_select (h : let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    (∀ x y, ∃ p q u v, RawRead T e p q u ∧ RawRead T e q p v ∧
      (T y x ↔ RawRead T e v u e) ∧
      ∀ a, (Contact.A T e a ∧ Contact.Match T x y e a) ↔ RawRead T e v u a) ∧
    (∀ x k, PointReturn (PointReturn T) x k ↔ PointReturn T x k) ∧
    (∀ k x i, T e k → T x i → (∀ t, Contact.A T k t → ¬ T x t) →
      ∀ t, Contact.A T x t → ¬ T k t) ∧
    (∀ a b x y z, RawRead T e a e x → RawRead T e b e y →
      (RawRead T e a y z ↔ RawRead T e b x z)) ∧
    (∃ x y i j, T x i ∧ T y j ∧ ¬ ∃ t, T x t ∧ T y t) ∧
    (∀ x y, ∃ k t, T k t ∧ Contact.Agree T k x y) ∧
    ∀ f d, (∀ t, Contact.A T e t → ¬ T f t) → T d e → T d f →
    ∀ k x y p q t s, T k e → T p e → T q e → Contact.A T f t → Contact.A T f s →
      Contact.Agree T f x y → Contact.Agree T f p t → Contact.Agree T f q s →
      Contact.Match T d t e x → Contact.Match T d p e y → Contact.Match T d s k x →
      Contact.Match T k y d q) :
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
    ((∀ x y, ∃ p q u v, RawRead T e p q u ∧ RawRead T e q p v ∧
      (T y x ↔ RawRead T e v u e) ∧
      ∀ a, (Contact.A T e a ∧ Contact.Match T x y e a) ↔ RawRead T e v u a) ∧
    (∀ x k, PointReturn (PointReturn T) x k ↔ PointReturn T x k) ∧
    (∀ k x i, T e k → T x i → (∀ t, Contact.A T k t → ¬ T x t) →
      ∀ t, Contact.A T x t → ¬ T k t) ∧
    (∀ a b x y z, RawRead T e a e x → RawRead T e b e y →
      (RawRead T e a y z ↔ RawRead T e b x z)) ∧
    (∃ x y i j, T x i ∧ T y j ∧ ¬ ∃ t, T x t ∧ T y t) ∧
    (∀ x y, ∃ k t, T k t ∧ Contact.Agree T k x y) ∧
    ∀ f d, (∀ t, Contact.A T e t → ¬ T f t) → T d e → T d f →
    ∀ k x y p q t s, T k e → T p e → T q e → Contact.A T f t → Contact.A T f s →
      Contact.Agree T f x y → Contact.Agree T f p t → Contact.Agree T f q s →
      Contact.Match T d t e x → Contact.Match T d p e y → Contact.Match T d s k x →
      Contact.Match T k y d q) ∧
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
    normalize_select (Q:=Q) (e:=e) ⟨sign,names,finish_inputs test⟩
  exact ⟨sol,graphs,add,mul,frame,finish_fold sol,dual,algebra⟩

theorem finish_exists :
    ∃ (X : Type) (Q : X → X → Prop) (e : X),
      rax_solution Q e (PathCompact Q e) (PathPartner Q e) ∧
      (let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    (∀ x y, ∃ p q u v, RawRead T e p q u ∧ RawRead T e q p v ∧
      (T y x ↔ RawRead T e v u e) ∧
      ∀ a, (Contact.A T e a ∧ Contact.Match T x y e a) ↔ RawRead T e v u a) ∧
    (∀ x k, PointReturn (PointReturn T) x k ↔ PointReturn T x k) ∧
    (∀ k x i, T e k → T x i → (∀ t, Contact.A T k t → ¬ T x t) →
      ∀ t, Contact.A T x t → ¬ T k t) ∧
    (∀ a b x y z, RawRead T e a e x → RawRead T e b e y →
      (RawRead T e a y z ↔ RawRead T e b x z)) ∧
    (∃ x y i j, T x i ∧ T y j ∧ ¬ ∃ t, T x t ∧ T y t) ∧
    (∀ x y, ∃ k t, T k t ∧ Contact.Agree T k x y) ∧
    ∀ f d, (∀ t, Contact.A T e t → ¬ T f t) → T d e → T d f →
    ∀ k x y p q t s, T k e → T p e → T q e → Contact.A T f t → Contact.A T f s →
      Contact.Agree T f x y → Contact.Agree T f p t → Contact.Agree T f q s →
      Contact.Match T d t e x → Contact.Match T d p e y → Contact.Match T d s k x →
      Contact.Match T k y d q) := by
  obtain ⟨X,Q,d⟩ := hs_direct_datum
  obtain ⟨e,h⟩ := finish_datum.mp d
  exact ⟨X,Q,e,(finish_select h).1,h⟩

#print axioms finish_fold
#print axioms finish_select
#print axioms finish_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
