import RHTableCriterion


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


theorem table_fold (s : rax_solution Q e K L) :
    hs_member K L (let T := Links L
    ((∀ k x y, (k = e ∨ ∃ t, T k t) →
      ∃ u v, RawRead T k k u u ∧ RawRead T k u k v ∧
      (T y x ↔ RawRead T e v u e) ∧
      ∀ H G, Contact.Paired T H G → ∀ i j a, H x i → G y j →
        ((Contact.A T k a ∧ Contact.Match T i j k a) ↔ RawRead T k v u a)) ∧
    (∀ x y, ∃ k i j, T k i ∧ ¬ T k j ∧ Contact.Agree T k x y) ∧
    ∀ f i, T f i → (∀ t, Contact.A T e t → ¬ T f t) →
    ∀ d k t p s q x y, T d e → T k e →
      Contact.Agree T f t p → Contact.Agree T f s q → Contact.Agree T f x y →
      Contact.Agree T e t s → Contact.Agree T e p q →
      Contact.Match T d t e x → Contact.Match T d s k x →
      (Contact.Match T d p e y ↔ Contact.Match T d q k y)) ∧
    (∀ a v, (∃ t, T a t) → KeepsShared T a v → ExactChange T a v) ∧
    (∀ x k, PointReturn (PointReturn T) x k ↔ PointReturn T x k) ∧
    (∀ k t x, T k t → (Contact.A T k x ↔ Origin T x ∨
      ∃ H G i, sc_pair T H G ∧ H k i ∧ H i x)) ∧
    ∀ Z, Z ↔ hs_member K L Z) := by
  have h := table_necessary (Q:=Links L) (e:=e)
    ⟨(hs_face_order s).2,K,L,(hs_both_inputs s).2⟩
  have old := finish_supply (table_supply h)
  obtain ⟨r,comm,_⟩ := (exact_cells (pivot_supply (weave_supply (reread_supply old))).1).mp (sample_supply (report_supply (reach_supply (pivot_supply (weave_supply (reread_supply old)))))).2.2.1
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  exact (hs_member_rule s _).mp ⟨h,fun _ _ live => live.elim (fun _ hit => exact_upgrade sym p comm hit),
    normalize_fixed sym p,fun _ _ _ kt => echo_orbit sym p kt _,
    hs_member_rule s⟩

/-- Selection on the marked presentation. The forward construction derives
    all three motion statements before either kernel is available. -/
theorem table_select (h : let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    (∀ k x y, (k = e ∨ ∃ t, T k t) →
      ∃ u v, RawRead T k k u u ∧ RawRead T k u k v ∧
      (T y x ↔ RawRead T e v u e) ∧
      ∀ H G, Contact.Paired T H G → ∀ i j a, H x i → G y j →
        ((Contact.A T k a ∧ Contact.Match T i j k a) ↔ RawRead T k v u a)) ∧
    (∀ x y, ∃ k i j, T k i ∧ ¬ T k j ∧ Contact.Agree T k x y) ∧
    ∀ f i, T f i → (∀ t, Contact.A T e t → ¬ T f t) →
    ∀ d k t p s q x y, T d e → T k e →
      Contact.Agree T f t p → Contact.Agree T f s q → Contact.Agree T f x y →
      Contact.Agree T e t s → Contact.Agree T e p q →
      Contact.Match T d t e x → Contact.Match T d s k x →
      (Contact.Match T d p e y ↔ Contact.Match T d q k y)) :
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
    ((∀ k x y, (k = e ∨ ∃ t, T k t) →
      ∃ u v, RawRead T k k u u ∧ RawRead T k u k v ∧
      (T y x ↔ RawRead T e v u e) ∧
      ∀ H G, Contact.Paired T H G → ∀ i j a, H x i → G y j →
        ((Contact.A T k a ∧ Contact.Match T i j k a) ↔ RawRead T k v u a)) ∧
    (∀ x y, ∃ k i j, T k i ∧ ¬ T k j ∧ Contact.Agree T k x y) ∧
    ∀ f i, T f i → (∀ t, Contact.A T e t → ¬ T f t) →
    ∀ d k t p s q x y, T d e → T k e →
      Contact.Agree T f t p → Contact.Agree T f s q → Contact.Agree T f x y →
      Contact.Agree T e t s → Contact.Agree T e p q →
      Contact.Match T d t e x → Contact.Match T d s k x →
      (Contact.Match T d p e y ↔ Contact.Match T d q k y)) ∧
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
    normalize_select (Q:=Q) (e:=e) ⟨sign,names,table_inputs test⟩
  exact ⟨sol,graphs,add,mul,frame,table_fold sol,dual,algebra⟩

theorem table_exists :
    ∃ (X : Type) (Q : X → X → Prop) (e : X),
      rax_solution Q e (PathCompact Q e) (PathPartner Q e) ∧
      (let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    (∀ k x y, (k = e ∨ ∃ t, T k t) →
      ∃ u v, RawRead T k k u u ∧ RawRead T k u k v ∧
      (T y x ↔ RawRead T e v u e) ∧
      ∀ H G, Contact.Paired T H G → ∀ i j a, H x i → G y j →
        ((Contact.A T k a ∧ Contact.Match T i j k a) ↔ RawRead T k v u a)) ∧
    (∀ x y, ∃ k i j, T k i ∧ ¬ T k j ∧ Contact.Agree T k x y) ∧
    ∀ f i, T f i → (∀ t, Contact.A T e t → ¬ T f t) →
    ∀ d k t p s q x y, T d e → T k e →
      Contact.Agree T f t p → Contact.Agree T f s q → Contact.Agree T f x y →
      Contact.Agree T e t s → Contact.Agree T e p q →
      Contact.Match T d t e x → Contact.Match T d s k x →
      (Contact.Match T d p e y ↔ Contact.Match T d q k y)) := by
  obtain ⟨X,Q,d⟩ := hs_direct_datum
  obtain ⟨e,h⟩ := table_datum.mp d
  exact ⟨X,Q,e,(table_select h).1,h⟩

#print axioms table_fold
#print axioms table_select
#print axioms table_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
