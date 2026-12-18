import RHRecenterMotion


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

/-- Read the two return rules and their consequences back
    on the normalized contact relation of a selected pair. -/
theorem recenter_fold (s : rax_solution Q e K L) :
    hs_member K L (let T := Links L
    ((((∃ x y, T x y) ∧
    (∀ k x y, (∃ t, T k t) →
      ∃ u v, RawRead T k k u u ∧ RawRead T k u k v ∧
      (∀ i, T i i → (T y x ↔ RawRead T i v u i)) ∧
      ∀ H G, Contact.Paired T H G → ∀ i j a, H x i → G y j →
        ((Contact.A T k a ∧ Contact.Match T i j k a) ↔ RawRead T k v u a)) ∧
    ∀ x y t, T y t ↔ ∃ o a z, Origin T o ∧
      PairLink T x y a o ∧ PairLink T a o x z ∧ T z t) ∧
    ((∃ e, T e e) ∧
    (∀ e, T e e → ∃ o f, Origin T o ∧ T f f ∧
    (∀ x, ∃ u v, LocalStep T e f x u ∧ PathTurn T f e x v) ∧
    (∀ k x y u v, LocalStep T e f x u → LocalStep T e f y v →
      (Contact.Agree T k x y ↔ Contact.Agree T k u v)) ∧
    (∀ x y, LocalStep T e f x y ↔ ProjectionLink T e o e x y) ∧
    (∀ x y, ProjectionLink T e o e x y ↔ IntrinsicSum T e x y) ∧
    hs_perp_motion T (PathTurn T f e) ∧ PathTurn T f e f e ∧
    ∀ x y, PathTurn T f e x y ↔
      ∃ z u, PathTurn T f e y z ∧ PathTurn T f e z u ∧ PathTurn T f e u x) ∧
    (∀ o a x y, Origin T o → (PairLink T o a x y ↔ IntrinsicSum T a x y)) ∧
    (∀ x y u, ∃ v, PairLink T x y u v ∧
      ∀ w, PairLink T x y u w ↔ Contact.Row T w v) ∧
    (∀ t x k, PairLink T t x t k ↔ Contact.A T k x ∧ Contact.Agree T k x k)) ∧
    (∀ Z, Z ↔ hs_member K L Z)))) := by
  have ee := (hs_face_order s).2
  have t := (hs_both_inputs s).2
  have h := recenter_unmarked.mp ⟨e,K,L,ee,t⟩
  exact (hs_member_rule s _).mp ⟨h,recenter_motion h,hs_member_rule s⟩

theorem recenter_select (h : let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    (∀ k x y, (k = e ∨ ∃ t, T k t) →
      ∃ u v, RawRead T k k u u ∧ RawRead T k u k v ∧
      (T y x ↔ RawRead T e v u e) ∧
      ∀ H G, Contact.Paired T H G → ∀ i j a, H x i → G y j →
        ((Contact.A T k a ∧ Contact.Match T i j k a) ↔ RawRead T k v u a)) ∧
    ∀ x y t, T y t ↔ ∃ o a z, Origin T o ∧
      PairLink T x y a o ∧ PairLink T a o x z ∧ T z t) :
    let C := PathCompact Q e
    let B := PathPartner Q e
    rax_solution Q e C B ∧
    (∀ U V, Concise.ContactInput.observe Q e U V ↔
      (∀ x y z, U x y z ↔ C x y z) ∧ (∀ x y z, V x y z ↔ B x y z)) ∧
    (∀ x y z, B x y z ↔ hs_dual C x y z) ∧
    hs_member C B (let T := Links B
    ((((∃ x y, T x y) ∧
    (∀ k x y, (∃ t, T k t) →
      ∃ u v, RawRead T k k u u ∧ RawRead T k u k v ∧
      (∀ i, T i i → (T y x ↔ RawRead T i v u i)) ∧
      ∀ H G, Contact.Paired T H G → ∀ i j a, H x i → G y j →
        ((Contact.A T k a ∧ Contact.Match T i j k a) ↔ RawRead T k v u a)) ∧
    ∀ x y t, T y t ↔ ∃ o a z, Origin T o ∧
      PairLink T x y a o ∧ PairLink T a o x z ∧ T z t) ∧
    ((∃ e, T e e) ∧
    (∀ e, T e e → ∃ o f, Origin T o ∧ T f f ∧
    (∀ x, ∃ u v, LocalStep T e f x u ∧ PathTurn T f e x v) ∧
    (∀ k x y u v, LocalStep T e f x u → LocalStep T e f y v →
      (Contact.Agree T k x y ↔ Contact.Agree T k u v)) ∧
    (∀ x y, LocalStep T e f x y ↔ ProjectionLink T e o e x y) ∧
    (∀ x y, ProjectionLink T e o e x y ↔ IntrinsicSum T e x y) ∧
    hs_perp_motion T (PathTurn T f e) ∧ PathTurn T f e f e ∧
    ∀ x y, PathTurn T f e x y ↔
      ∃ z u, PathTurn T f e y z ∧ PathTurn T f e z u ∧ PathTurn T f e u x) ∧
    (∀ o a x y, Origin T o → (PairLink T o a x y ↔ IntrinsicSum T a x y)) ∧
    (∀ x y u, ∃ v, PairLink T x y u v ∧
      ∀ w, PairLink T x y u w ↔ Contact.Row T w v) ∧
    (∀ t x k, PairLink T t x t k ↔ Contact.A T k x ∧ Contact.Agree T k x k)) ∧
    (∀ Z, Z ↔ hs_member C B Z)))) := by
  intro C B
  obtain ⟨sign,names,test⟩ := h
  obtain ⟨sol,graphs,dual,_⟩ :=
    transit_select (Q:=Q) (e:=e) ⟨sign,names,recenter_supply test⟩
  exact ⟨sol,graphs,dual,recenter_fold sol⟩

theorem recenter_exists :
    ∃ (X : Type) (Q : X → X → Prop) (e : X),
      rax_solution Q e (PathCompact Q e) (PathPartner Q e) ∧
      (let T := Links (PathPartner Q e)
       ((∃ x y, T x y) ∧
    (∀ k x y, (∃ t, T k t) →
      ∃ u v, RawRead T k k u u ∧ RawRead T k u k v ∧
      (∀ i, T i i → (T y x ↔ RawRead T i v u i)) ∧
      ∀ H G, Contact.Paired T H G → ∀ i j a, H x i → G y j →
        ((Contact.A T k a ∧ Contact.Match T i j k a) ↔ RawRead T k v u a)) ∧
    ∀ x y t, T y t ↔ ∃ o a z, Origin T o ∧
      PairLink T x y a o ∧ PairLink T a o x z ∧ T z t) ∧
       ((∃ e, T e e) ∧
    (∀ e, T e e → ∃ o f, Origin T o ∧ T f f ∧
    (∀ x, ∃ u v, LocalStep T e f x u ∧ PathTurn T f e x v) ∧
    (∀ k x y u v, LocalStep T e f x u → LocalStep T e f y v →
      (Contact.Agree T k x y ↔ Contact.Agree T k u v)) ∧
    (∀ x y, LocalStep T e f x y ↔ ProjectionLink T e o e x y) ∧
    (∀ x y, ProjectionLink T e o e x y ↔ IntrinsicSum T e x y) ∧
    hs_perp_motion T (PathTurn T f e) ∧ PathTurn T f e f e ∧
    ∀ x y, PathTurn T f e x y ↔
      ∃ z u, PathTurn T f e y z ∧ PathTurn T f e z u ∧ PathTurn T f e u x) ∧
    (∀ o a x y, Origin T o → (PairLink T o a x y ↔ IntrinsicSum T a x y)) ∧
    (∀ x y u, ∃ v, PairLink T x y u v ∧
      ∀ w, PairLink T x y u w ↔ Contact.Row T w v) ∧
    (∀ t x k, PairLink T t x t k ↔ Contact.A T k x ∧ Contact.Agree T k x k))) := by
  obtain ⟨X,Q,d⟩ := hs_direct_datum
  obtain ⟨e,h⟩ := recenter_datum.mp d
  have s := (recenter_select h).1
  have t := (hs_member_rule s _).mpr (recenter_fold s)
  exact ⟨X,Q,e,s,t.1,t.2.1⟩

#print axioms recenter_fold
#print axioms recenter_select
#print axioms recenter_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
