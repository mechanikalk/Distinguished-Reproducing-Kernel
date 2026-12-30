import BVAlgebra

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X}

/-- A vanishing difference passes every squared numerator test.
    The two clearings need not be the same. -/
theorem bv_square (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (null : BVNull Q e o p x) (hu : Whole Q e o u)
    (dx : am_mul Q e o d x u) (hd : rc_count Q e o d)
    (uu : am_mul Q e o u u r) : CountDvd Q e o p r := by
  obtain ⟨c,b,k,hc,pc,hb,cx,pb⟩ := null
  obtain ⟨v,db,_⟩ := am_total w (cd_axis w hd) b
  obtain ⟨t,dk,_⟩ := am_total w (cd_axis w hd) k
  have cu := packet_commute w dx cx dk
  have pv := packet_commute w db pb dk
  obtain ⟨i,hi,cc⟩ := cd_mul w hc hc
  obtain ⟨j,_,pp⟩ := cd_mul w hp.1 hp.1
  have hv := whole_mul w (.inl hd) hb db
  obtain ⟨m,vv,_⟩ := am_total w (am_star_axis w (whole_real w hv)) v
  obtain ⟨s,tt,_⟩ := am_total w (am_star_axis w (whole_real w (whole_mul w (.inl hc) hu cu))) t
  have ps := cd_trans w (show CountDvd Q e o p j from ⟨p,hp.1,pp⟩)
    ⟨m,whole_square w hv vv,aq_quad w pv pv pp vv tt⟩
  exact (count_euclid w hp hi (whole_square w hu uu) (aq_quad w cu cu cc uu tt) ps).resolve_left
    (fun hit => pc ((bhc_square w hp hc cc).mp hit))

theorem bv_equal (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (same : SameRow Q a x) : BVAt Q e o p x a := by
  have pe : ¬ CountDvd Q e o p e := by
    rintro ⟨_,hd,pd⟩
    exact hp.2.2.1 (factor_one w hp.1 hd pd).1
  exact ⟨o,(rc_add_zero w am_refl).mpr same,e,o,o,count_one w,pe,.inl (rc_null am_refl),
    am_one_left,am_zero_right w (cd_axis w hp.1)⟩

theorem bv_blank (w : rw_marked Q e o f M D P)
    (atZero : BVAt Q e o p x o) : BVNull Q e o p x := by
  obtain ⟨z,oz,d,b,k,hd,pd,hb,dz,pb⟩ := atZero
  exact ⟨d,b,k,hd,pd,hb,am_move w dz am_refl ((rc_add_zero w am_refl).mp
    (an_swap w oz)) am_refl,pb⟩

#print axioms bv_square
#print axioms bv_equal
#print axioms bv_blank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
