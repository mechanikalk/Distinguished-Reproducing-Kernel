import RHRecenterReturn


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

/-- A single contact and the contact return law force the existence
    of a diagonal contact. No preferred mark is supplied. -/
theorem recenter_mark (ret : ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t)
    (hit : Q x y) : ∃ e, Q e e := by
  obtain ⟨o,a,blank,link⟩ := (recenter_split.mp ret).1 x x y hit
  have h := (link (fun _ s => Origin Q s ∨ ∃ e, Q e e)
    (fun e ee _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      ⟨fun _ => .inr ⟨e,ee⟩,fun _ => .inr ⟨e,ee⟩⟩)).mpr (.inl blank)
  exact h.elim (fun zero => (zero y hit).elim) id

theorem recenter_at (h : (∀ k x y, (∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (∀ i, Q i i → (Q y x ↔ RawRead Q i v u i)) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e) :
    (∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t := by
  refine ⟨?_,h.2⟩
  intro k x y live
  have kt : ∃ t, Q k t := live.elim (fun ke => ke.symm ▸ (show ∃ t, Q e t from ⟨e,ee⟩)) id
  obtain ⟨u,v,p,q,all,rest⟩ := h.1 k x y kt
  exact ⟨u,v,p,q,all e ee,rest⟩

/-- The same two witnesses read back the contact at every unit. -/
theorem recenter_all (s : rax_solution Q e K L) (ee : Q e e) :
    (∀ k x y, (∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (∀ i, Q i i → (Q y x ↔ RawRead Q i v u i)) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t := by
  have first := (table_necessary ⟨ee,K,L,s⟩).1
  obtain ⟨sym,_,whole⟩ := self_return_iff.mp (table_cells first)
  refine ⟨?_,recenter_return s ee⟩
  intro k x y live
  obtain ⟨u,v,p,q,contact,rest⟩ := first k x y (.inr live)
  refine ⟨u,v,p,q,?_,rest⟩
  intro i ii
  obtain ⟨U,V,t⟩ := (act_loop s ee).mpr ii
  have wh := (self_return_iff.mp (table_cells (table_necessary ⟨ii,U,V,t⟩).1)).2.2
  exact (contact.trans (raw_contact sym ee whole v u).symm).trans (raw_contact sym ii wh v u)

theorem recenter_unmarked :
    (∃ e K L, Q e e ∧ rax_solution Q e K L) ↔
    (∃ x y, Q x y) ∧
    (∀ k x y, (∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (∀ i, Q i i → (Q y x ↔ RawRead Q i v u i)) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t := by
  constructor
  · rintro ⟨e,K,L,ee,s⟩
    exact ⟨⟨e,e,ee⟩,recenter_all s ee⟩
  rintro ⟨⟨x,y,xy⟩,h⟩
  obtain ⟨e,ee⟩ := recenter_mark h.2 xy
  obtain ⟨_,K,L,s⟩ := recenter_criterion.mpr (recenter_at h ee)
  exact ⟨e,K,L,ee,s⟩

/-- Without a positive entry both tests admit the empty table,
    even if there are names. -/
theorem recenter_empty (empty : ∀ x y, ¬ Q x y) :
    ((∀ k x y, (∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (∀ i, Q i i → (Q y x ↔ RawRead Q i v u i)) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) ∧ ¬ (∃ e K L, Q e e ∧ rax_solution Q e K L) := by
  refine ⟨⟨?_,?_⟩,fun ⟨e,_,_,ee,_⟩ => empty e e ee⟩
  · rintro k _ _ ⟨t,kt⟩
    exact (empty k t kt).elim
  intro x y t
  exact ⟨fun yt => (empty y t yt).elim,fun ⟨_,_,z,_,_,_,zt⟩ => (empty z t zt).elim⟩

#print axioms recenter_mark
#print axioms recenter_at
#print axioms recenter_all
#print axioms recenter_unmarked
#print axioms recenter_empty
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
