import BSDCell

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}


/-- Only one full pair of label graphs splits. The two readings can
    therefore be recognized by comparing to a single fixed cell. -/
theorem bsd_one_cell (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ∃ u v k l, K u v k ∧ L u v l ∧ am_mul Q e o k l e ∧ BSDHidden Q K L u v ∧
      ∀ x y, BSDHidden Q K L x y ↔ SameCell K L x y u v := by
  obtain ⟨u,v,a,b,k,l,_,uv,vu,ne,uk,ul,vk,vl,_,_,ab,_,kl,i,j,_,two,three,prod,_⟩ :=
    sight_collision w kc lc
  have cells := (sight_cell w kc lc).mp ⟨⟨k,uk,vk⟩,l,ul,vl⟩
  refine ⟨u,v,k,l,uk,ul,kl,bsd_split w kc lc uv vu cells ne,?_⟩
  intro x y
  obtain ⟨t,xy,_⟩ := ap_total w x y
  have flip := fun (same : SameCell K L x y u v) =>
    show SameCell K L x y v u from
      ⟨fun z => (same.1 z).trans (cells.1 z),fun z => (same.2 z).trans (cells.2 z)⟩
  constructor
  · intro hit
    obtain ⟨z,tt,_⟩ := am_total w xy.1 t
    obtain ⟨_,aa,_⟩ := am_total w uv.1 a
    have jz := (bsd_hidden w kc lc xy tt two three).mp hit
    have other := ag_distrib w (an_swap w ab) prod aa (am_zero_right w uv.1)
    rcases rr_square_split w tt (am_move w aa am_refl am_refl (an_unique w other jz)) with ta|ta
    · exact (sight_cell w kc lc).mp (hs_value_cells w kc lc
        (ap_compat w xy am_refl am_refl ta) uv)
    have tb := an_unique w (an_swap w ta) ab
    have back := (sight_cell w kc lc).mp (hs_value_cells w kc lc
      (ap_compat w xy am_refl am_refl tb) vu)
    exact ⟨fun z => (back.1 z).trans (cells.1 z).symm,fun z => (back.2 z).trans (cells.2 z).symm⟩
  intro same
  rcases hs_row_cases w t a with ta|diff
  · exact bsd_split w kc lc xy vu (flip same) (fun tb => ne (am_trans (am_rev ta) tb))
  exact bsd_split w kc lc xy uv same diff

#print axioms bsd_one_cell
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
