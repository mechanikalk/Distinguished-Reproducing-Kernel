import RHUnitRowCover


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

theorem unitrow_detect (back : ∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)
    (ee : Q e e) (xt : Q x t) (ex : Contact.A Q e x) :
    ∃ H G i, Contact.Paired Q H G ∧ H e i ∧ Q i x := by
  obtain ⟨_,_,_,_,all⟩ := back e x ee
  have read := ((all Eq Eq (repeat_paired.mpr (sc_refl Q)) e x rfl rfl).2 x).mp ⟨ex,raw_self⟩
  exact (table_transfer read raw_self).2.2.resolve_left (fun z => z t xt)

/-- First recover symmetry on images of a diagonal name. -/
theorem unitrow_image (back : ∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)
    (ee : Q e e) (p : Contact.Paired Q H G) (ei : H e i) (ix : Q i x) : Q x i := by
  obtain ⟨y,yx⟩ := p.2.1.2.1 x
  obtain ⟨_,_,_,_,all⟩ := back e y ee
  exact (all H G p i x ei yx).1.mpr ((p.2.2 ei yx).mpr ix)

/-- Two detections suffice without symmetry of the input table. -/
theorem unitrow_reach (back : ∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)
    (ee : Q e e) (xt : Q x t) (ex : Contact.A Q e x) :
    ∃ H G, Contact.Paired Q H G ∧ H e x := by
  obtain ⟨_,_,i,p,ei,ix⟩ := unitrow_detect back ee xt ex
  obtain ⟨_,_,j,q,ej,ji⟩ := unitrow_detect back ee ix ((p.1.2.2 ei e).mp (.inl am_refl))
  have xj := (q.1.2.2 ej x).mp (local_incidence ex)
  have row := ge_touch (frame_direction.mp xj) (unitrow_image back ee p ei ix) ji
  exact ⟨_,_,reread_names q,j,ej,am_rev row⟩

theorem unitrow_symmetry (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) :
    ∀ x y, Q x y → Q y x := by
  intro x y xy
  obtain ⟨e,_,_,ee,ex,_⟩ := unitrow_cover h.2 xy
  obtain ⟨_,_,p,hit⟩ := unitrow_reach h.1 ee xy ex
  exact unitrow_image h.1 ee p hit xy

theorem unitrow_orbit (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) :
    ∀ k x t s, Q k t → Q x s → Contact.A Q k x →
      ∃ H G, Contact.Paired Q H G ∧ H k x := by
  intro k x t s kt xs kx
  obtain ⟨e,_,_,ee,ek,_⟩ := unitrow_cover h.2 kt
  obtain ⟨_,_,p,u⟩ := unitrow_reach h.1 ee kt ek
  have ex := local_incidence ((p.1.2.2 u x).mpr (local_incidence kx))
  obtain ⟨_,_,q,v⟩ := unitrow_reach h.1 ee xs ex
  exact ⟨_,_,repeat_paired.mpr (sc_join (rb_shift_back (repeat_paired.mp p))
    (repeat_paired.mp q)),e,u,v⟩

#print axioms unitrow_detect
#print axioms unitrow_image
#print axioms unitrow_reach
#print axioms unitrow_symmetry
#print axioms unitrow_orbit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
