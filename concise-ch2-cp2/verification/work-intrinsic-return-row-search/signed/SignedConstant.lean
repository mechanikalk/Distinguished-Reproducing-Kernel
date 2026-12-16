import SignedRebase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

variable {H J R N : X → X → Prop}

/-- Recover the two incidence predicates as the two zero-output tests. -/
theorem hs_links_cells (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    (∀ x y, Links K x y ↔ K x y o) ∧ (∀ x y, Links L x y ↔ L x y o) := by
  have k := au_links first
  have l := au_links second
  rcases rt_decide w with loop|off
  · obtain ⟨a,b⟩ := (ac_links w).1 loop
    obtain ⟨c,d⟩ := (ac_vanish w).1 loop
    exact ⟨fun x y => (k x y).trans ((b x y).symm.trans ((d x y).symm.trans (first x y o).symm)),
      fun x y => (l x y).trans ((a x y).symm.trans ((c x y).symm.trans (second x y o).symm))⟩
  obtain ⟨a,b⟩ := (ac_links w).2 off
  obtain ⟨c,d⟩ := (ac_vanish w).2 off
  exact ⟨fun x y => (k x y).trans ((a x y).symm.trans ((c x y).symm.trans (first x y o).symm)),
    fun x y => (l x y).trans ((b x y).symm.trans ((d x y).symm.trans (second x y o).symm))⟩

theorem hs_blank (w : rw_marked Q e o f M D P)
    (d : Equivalent Q R ∨ Equivalent (po_flip Q o) R) (blank : Origin R j) : SameRow Q j o := by
  apply (am_is_zero w).mp
  rcases d with h|h
  · exact (h.origin _).mpr blank
  exact (mi_origin (an_map w).1).mp ((h.origin _).mpr blank)

/-- The index and output of one constant row recover zero and one
    together. Every representative of either row works on both faces. -/
theorem hs_constant_cells (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    (ConstantRow K j i ↔ SameRow Q j o ∧ SameRow Q e i) ∧
    (ConstantRow L j i ↔ SameRow Q j o ∧ SameRow Q e i) := by
  obtain ⟨k,l⟩ := hs_links_cells w first second
  have sides := au_pair w first second
  have dk : Equivalent Q (Links K) ∨ Equivalent (po_flip Q o) (Links K) :=
    sides.elim (fun t => .inl t.1) (fun t => .inr t.2)
  have dl : Equivalent Q (Links L) ∨ Equivalent (po_flip Q o) (Links L) :=
    sides.elim (fun t => .inr t.2) (fun t => .inl t.1)
  have val (jo : SameRow Q j o) (x : X) : ap_value Q e o j x o :=
    ap_compat w (ap_zero w x) (am_rev jo) am_refl am_refl
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro h
    have ei := (hs_unit_iff w first).mp ⟨j,h⟩
    refine ⟨hs_blank w dk ?_,ei⟩
    intro x jx
    have io := ac_compact_unique w ((first j x i).mp (h x))
      ((first j x o).mp ((k j x).mp jx))
    exact am_one_live w (am_trans ei io)
  · rintro ⟨jo,ei⟩ x
    obtain ⟨a,p,s⟩ := (ac_unit w (val jo x)).1
    exact (first _ _ _).mpr ⟨a,p,hs_shift_move w s am_refl ei⟩
  · intro h
    have ei := (hs_partner_unit w second).mp ⟨j,h⟩
    refine ⟨hs_blank w dl ?_,ei⟩
    intro x jx
    have io := ac_partner_unique w ((second j x i).mp (h x))
      ((second j x o).mp ((l j x).mp jx))
    exact am_one_live w (am_trans ei io)
  rintro ⟨jo,ei⟩ x
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact (second j x i).mpr ⟨o,o,e,val jo x,(zero o).1,
    ⟨e,e,(zero e).2,am_one_left,am_one_left⟩,
    .inr (am_move w (am_one_right w am_unit) am_refl ei am_refl)⟩

#print axioms hs_links_cells
#print axioms hs_blank
#print axioms hs_constant_cells
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
