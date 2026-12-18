import RHFinishClosure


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



/-- The old cell equation is the identity change at the mark. -/
theorem table_cells (h : ∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) :
    ∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a := by
  intro x y
  obtain ⟨u,v,l,r,xy,all⟩ := h e x y (.inl rfl)
  exact ⟨e,u,u,v,l,r,xy,fun a => all Eq Eq (repeat_paired.mpr (sc_refl Q)) x y a rfl rfl⟩

/-- Detection transfers through cell equality, even at a reference
    without a diagonal contact. -/
theorem table_transfer (read : RawRead Q k x y a) (m : Contact.Match Q i j k a) :
    RawRead Q k i j a := by
  refine ⟨read.1,m,?_⟩
  rcases read.2.2 with z|⟨H,G,b,p,xb,by'⟩
  · exact .inl z
  obtain ⟨c,ic⟩ := p.1.1 i
  exact .inr ⟨H,G,c,p,ic,(raw_chain m (raw_flip read.2.1) H G p c b ic xb).mpr by'⟩

/-- The aligned points return their own names in their own direction
    after any paired change. -/
theorem table_own (h : ∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a))
    (p : Contact.Paired Q H G) (kt : Q k t) (ki : H k i) (xj : G x j) :
    Contact.A Q k x ↔ RawRead Q k i j x := by
  refine ⟨?_,fun r => r.1⟩
  intro kx
  obtain ⟨_,_,_,_,_,all⟩ := h k k x (.inr ⟨t,kt⟩)
  have r := (all Eq Eq (repeat_paired.mpr (sc_refl Q)) k x x rfl rfl).mp ⟨kx,raw_self⟩
  exact table_transfer r ((all H G p i j x ki xj).mpr r).2

theorem table_detect (h : ∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a))
    (kt : Q k t) (xs : Q x s) (kx : Contact.A Q k x) :
    ∃ H G i, Contact.Paired Q H G ∧ H k i ∧ Q i x :=
  ((table_own h (repeat_paired.mpr (sc_refl Q)) kt rfl rfl).mp kx).2.2.resolve_left
    (fun z => z s xs)

/-- Two detections put every live aligned point in the orbit. -/
theorem table_orbit (h : ∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) :
    ∀ k x t s, Q k t → Q x s → Contact.A Q k x →
      ∃ H G, Contact.Paired Q H G ∧ H k x := by
  intro k x t s kt xs kx
  obtain ⟨_,_,i,p,ki,ix⟩ := table_detect h kt xs kx
  obtain ⟨_,_,j,q,kj,ji⟩ := table_detect h kt ix ((p.1.2.2 ki k).mp (.inl am_refl))
  have xj := (q.1.2.2 kj x).mp (local_incidence kx)
  have sym := (self_return_iff.mp (table_cells h)).1
  have row := ge_touch (frame_direction.mp xj) (sym _ _ ix) ji
  exact ⟨_,_,reread_names q,j,kj,am_rev row⟩

/-- A common reconstructed output under all paired changes implies
    invariance of the entire comparison table. -/
theorem table_commute (h : ∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) :
    hs_pair_order Q := by
  obtain ⟨sym,ee,whole⟩ := self_return_iff.mp (table_cells h)
  apply reread_invariant.mpr
  intro H G p x y i j xi yj
  obtain ⟨a,r⟩ := ((raw_whole sym ee).mp whole).2 x y
  obtain ⟨_,_,_,_,_,all⟩ := h e x y (.inl rfl)
  have out := (all Eq Eq (repeat_paired.mpr (sc_refl Q)) x y a rfl rfl).mp ⟨r.1,r.2.1⟩
  exact raw_chain r.2.1 (raw_flip ((all H G p i j a xi yj).mpr out).2)

/-- Point recognition, reciprocal perpendicularity and order
    at the unit follow from universal return. -/
theorem table_recover (h : ∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) :
    (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ∧
    (∀ a b x y z, RawRead Q e a e x → RawRead Q e b e y →
      (RawRead Q e a y z ↔ RawRead Q e b x z)) := by
  have cells := table_cells h
  obtain ⟨sym,ee,whole⟩ := self_return_iff.mp cells
  have quiet := (reread_directions cells).2.1.mpr (table_orbit h)
  have diag : ∀ x a, RawRead Q e x x a → (Origin Q a ↔ Origin Q x) := by
    intro x a r
    constructor
    · intro za j xj
      obtain ⟨H,G,i,p,xi,ix⟩ := table_detect h xj xj (.inl am_refl)
      obtain ⟨s,es⟩ := p.1.1 e
      exact za s (sym _ _ ((r.2.1 H G p i s xi es).mp ix))
    intro zx
    rcases r.2.2 with z|⟨_,_,i,_,_,ix⟩
    · exact z
    exact (zx i (sym _ _ ix)).elim
  have point := reread_recognize sym ((raw_whole sym ee).mp whole).2 diag
  exact ⟨cells,cancel_fixed point,quiet,(reread_transpose cells).mpr (table_commute h)⟩

#print axioms table_cells
#print axioms table_transfer
#print axioms table_own
#print axioms table_detect
#print axioms table_orbit
#print axioms table_commute
#print axioms table_recover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
