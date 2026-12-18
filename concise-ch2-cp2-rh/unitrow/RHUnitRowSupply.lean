import RHUnitRowTotal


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

theorem unitrow_cells (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e) :
    ∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a :=
  self_return_iff.mpr ⟨unitrow_symmetry h,ee,(raw_whole (unitrow_symmetry h) ee).mpr
    ⟨unitrow_run h ee,unitrow_total h ee⟩⟩

theorem unitrow_point (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e) :
    ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k := by
  have sym := unitrow_symmetry h
  apply reread_recognize sym (unitrow_total h ee)
  intro x a r
  constructor
  · intro za t xt
    obtain ⟨k,_,_,kk,kx,_⟩ := unitrow_cover h.2 xt
    obtain ⟨_,_,p,hit⟩ := unitrow_reach h.1 kk xt kx
    obtain ⟨i,ki⟩ := p.2.1.1 k
    have q := repeat_paired.mpr (sc_join (rb_shift_back (repeat_paired.mp p))
      (sc_swap sym (repeat_paired.mp p)))
    obtain ⟨j,ej⟩ := q.1.1 e
    have ix := sym _ _ ((p.2.2 hit ki).mp kk)
    exact za j (sym _ _ ((r.2.1 _ _ q i j ⟨k,hit,ki⟩ ej).mp ix))
  intro zx
  rcases r.2.2 with zero|⟨_,_,i,_,_,ix⟩
  · exact zero
  exact (zx i (sym _ _ ix)).elim

/-- All paired changes commute on rows. The input compared only
    the images of one row at each unit. -/
theorem unitrow_order (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e) : hs_pair_order Q := by
  have cells := unitrow_cells h ee
  apply (reread_order cells).1.mp
  intro H G p y u v a eu yv
  exact (reread_equal cells).mp (unitrow_invariant h ee p eu yv) a

/-- The auxiliary unit and a completely arbitrary live reference
    can now be used together. No motion or solution is supplied. -/
theorem unitrow_first (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e) :
    ∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) := by
  have cells := unitrow_cells h ee
  exact table_return.mpr ⟨cells,cancel_fixed (unitrow_point h ee),
    (reread_directions cells).2.1.mpr (unitrow_orbit h),
    (reread_transpose cells).mpr (unitrow_order h ee)⟩

/-- The same witnesses work simultaneously for all units. -/
theorem unitrow_supply (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) :
    (∀ k x y, (∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (∀ i, Q i i → (Q y x ↔ RawRead Q i v u i)) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t := by
  refine ⟨?_,h.2⟩
  intro k x y live
  obtain ⟨t,kt⟩ := live
  obtain ⟨e,ee⟩ := recenter_mark h.2 kt
  obtain ⟨u,v,p,q,contact,rest⟩ := unitrow_first h ee k x y (.inr ⟨t,kt⟩)
  refine ⟨u,v,p,q,?_,rest⟩
  intro i ii
  have sym := unitrow_symmetry h
  have wh {j : X} (jj : Q j j) := (self_return_iff.mp (unitrow_cells h jj)).2.2
  exact (contact.trans (raw_contact sym ee (wh ee) v u).symm).trans (raw_contact sym ii (wh ii) v u)

#print axioms unitrow_cells
#print axioms unitrow_point
#print axioms unitrow_order
#print axioms unitrow_first
#print axioms unitrow_supply
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
