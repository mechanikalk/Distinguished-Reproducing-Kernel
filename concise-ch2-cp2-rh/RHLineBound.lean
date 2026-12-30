import RHCasimir
import RHPlaneGap

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s a c k r x d b h m : X}

/-- For a critical point r and x = s-r the trace defect c = s+s*−1
    satisfies c² + N(x−x*) = 4N(x). The remainder is a real square. -/
theorem line_bound (w : rw_marked Q e o f M D P)
    (sa : am_star Q e o s a) (ec : IntrinsicSum Q e c k) (sk : IntrinsicSum Q s a k)
    (rt : Critical Q e o r) (rx : IntrinsicSum Q r x s) (xd : NormAt Q e o x d)
    (cc : am_mul Q e o c c b) (dd : IntrinsicSum Q d d h) (hh : IntrinsicSum Q h h m) :
    ∃ v, ro_real_square Q e o v ∧ IntrinsicSum Q b v m := by
  have g := an_group w
  have total := g.reversible.toProbeSum.total
  obtain ⟨t,sr,re⟩ := rt
  obtain ⟨y,sx,xy⟩ := id xd
  obtain ⟨_,ty'⟩ := total t y
  have eq := am_star_congr w (ap_star_add w sr sx rx ty') sa am_refl
  have ty := (ag_rows w am_refl am_refl eq).mp ty'
  obtain ⟨_,xc⟩ := total x y
  have xc' := (ag_rows w am_refl am_refl (g.cancel (raq_medial w rx ty re xc sk) ec am_refl)).mp xc
  have ax := ad_axis w xy
  have ay := am_star_axis w (am_star_rev w sx)
  have yx := aq_comm w xy ay
  obtain ⟨i,xx,_⟩ := am_total w ax x
  obtain ⟨j,yy,_⟩ := am_total w ay y
  obtain ⟨_,ij⟩ := total i j
  obtain ⟨_,v,yz,zv,_⟩ := plane_distance w x y
  have yd : NormAt Q e o y d := ⟨x,am_star_rev w sx,yx⟩
  have gap := plane_gap w (norm_pair_axis w xd) (norm_pair_axis w yd)
    yz zv (hs_pair_product w sx xx) (hs_pair_product w (am_star_rev w sx) yy) dd ij
  obtain ⟨_,mulx,_⟩ := am_total w ax c
  obtain ⟨_,muly,_⟩ := am_total w ay c
  have ih := raq_medial w (ag_distrib w xc' xx xy mulx)
    (ag_distrib w (an_swap w xc') yy yx muly) ij dd (ad_right w g xc' mulx muly cc)
  exact ⟨v,ro_diag w zv,defect_assoc w (an_swap w ih) gap hh⟩

#print axioms line_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
