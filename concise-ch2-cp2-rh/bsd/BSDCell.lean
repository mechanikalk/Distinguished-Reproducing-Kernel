import FibreJoint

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


/-- Two cells agree in both tables, but their doubles separate. -/
def BSDHidden (Q : X → X → Prop) (K L : X → X → X → Prop) (x y : X) : Prop :=
  ∃ u v r s, SameCell K L x y u v ∧ IntrinsicSum Q x x r ∧
    IntrinsicSum Q u u s ∧ ¬ SameCell K L r y s v

theorem bsd_split (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (xy : ap_value Q e o x y a) (uv : ap_value Q e o u v b)
    (same : SameCell K L x y u v) (ne : ¬ SameRow Q a b) :
    BSDHidden Q K L x y := by
  obtain ⟨r,xr⟩ := (sight_scale w).1 x
  obtain ⟨s,us⟩ := (sight_scale w).1 u
  exact ⟨u,v,r,s,same,xr,us,fun eq => ne ((sight_two w kc lc xy uv xr us).mpr ⟨same,eq⟩)⟩

/-- Eliminate the unobserved alternative in both directions. -/
theorem bsd_hidden (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (xy : ap_value Q e o x y a) (aa : am_mul Q e o a a z)
    (two : IntrinsicSum Q e e i) (three : IntrinsicSum Q i e j) :
    BSDHidden Q K L x y ↔ IntrinsicSum Q j z o := by
  constructor
  · rintro ⟨u,v,r,s,same,xr,us,diff⟩
    obtain ⟨b,uv,_⟩ := ap_total w u v
    have ne : ¬ SameRow Q a b := fun eq => diff ((sight_two w kc lc xy uv xr us).mp eq).2
    obtain ⟨neg,prod⟩ := (hs_match_ambiguity w two three xy uv
      (hs_match_tables kc lc ((sight_cell w kc lc).mpr same))).resolve_left ne
    exact ag_distrib w (an_swap w neg) prod aa (am_zero_right w xy.1)
  intro root
  obtain ⟨u,v,b,c,k,l,_,uv,vu,ne,uk,ul,vk,vl,_,_,neg,_,_,_,_,_,two',three',prod,_⟩ :=
    sight_collision w kc lc
  have eq := (an_group w).single
    ((ag_rows w ((an_group w).single two' two) am_refl am_refl).mp three') three
  obtain ⟨t,bb,_⟩ := am_total w uv.1 b
  have jt := ag_distrib w (an_swap w neg) (am_move w prod am_refl am_refl eq) bb
    (am_zero_right w uv.1)
  have bz := am_move w bb am_refl am_refl (an_unique w jt root)
  have cells := (sight_cell w kc lc).mp ⟨⟨k,uk,vk⟩,l,ul,vl⟩
  rcases rr_square_split w aa bz with ab|opp
  · have same := ap_compat w xy am_refl am_refl ab
    have left := (sight_cell w kc lc).mp (hs_value_cells w kc lc same uv)
    exact bsd_split w kc lc same vu
      ⟨fun t => (left.1 t).trans (cells.1 t),fun t => (left.2 t).trans (cells.2 t)⟩ ne
  have ac := an_unique w (an_swap w opp) neg
  have same := ap_compat w xy am_refl am_refl ac
  have right := (sight_cell w kc lc).mp (hs_value_cells w kc lc same vu)
  exact bsd_split w kc lc same uv
    ⟨fun t => (right.1 t).trans (cells.1 t).symm,fun t => (right.2 t).trans (cells.2 t).symm⟩
    (fun cb => ne (am_rev cb))

#print axioms BSDHidden
#print axioms bsd_split
#print axioms bsd_hidden
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
