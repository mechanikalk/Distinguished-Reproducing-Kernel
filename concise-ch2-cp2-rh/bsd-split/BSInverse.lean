import BSProduct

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


/-- Compare the two readings u + va and u - va inside the same axis.
    A live reading has a live partner. Their product is rational. -/
theorem bs_inverse (w : rw_marked Q e o f M D P)
    (aa : am_mul Q e o a a s) (rs : ZRational Q e o s) (na : ¬ ZRational Q e o a)
    (hx : BSRow Q e o a x) (nx : ¬ SameRow Q x o) :
    ∃ r, BSRow Q e o a r ∧ am_mul Q e o x r e := by
  have grp := an_group w
  have ra := ad_axis w aa
  have rx := bs_axis w ra hx
  obtain ⟨u,v,t,ru,rv,va,ut⟩ := hx
  have rt := am_closed w va ra
  obtain ⟨y,ty⟩ := grp.reversible.onto t u
  have ry := az_diff_axis w rt (zr_axis w ru) ty
  have ny : ¬ SameRow Q y o := by
    intro yo
    have tu := (rc_add_zero w yo).mp ty
    rcases ro_cases w v with vo|nv
    · have to' := (am_zero w va).mpr (.inl vo)
      exact nx (am_trans (am_rev ((rc_add_zero w to').mp ut)) (am_trans (am_rev tu) to'))
    exact na (bp_div w rv ru nv (am_move w va am_refl am_refl tu))
  obtain ⟨h,vh,_⟩ := grp.inverse v
  obtain ⟨l,ha,_⟩ := am_total w (zr_axis w (zr_neg w rv vh)) a
  have tl := ad_right w grp vh va ha am_zero_left
  have ly := defect_assoc w (an_swap w ty) tl (grp.reversible.toProbeSum.zero (ra_origin w) y).2
  have hy : BSRow Q e o a y := ⟨u,h,l,ru,zr_neg w rv vh,ha,ly⟩
  obtain ⟨U,uu,_⟩ := am_total w (zr_axis w ru) u
  obtain ⟨V,vv,_⟩ := am_total w (zr_axis w rv) v
  obtain ⟨T,vs,_⟩ := am_total w (zr_axis w (zr_mul w rv rv vv)) s
  have tt := rr_square_product w vv aa va vs
  obtain ⟨m,yx,_⟩ := am_total w ry x
  have rm := zr_sub w (zr_mul w ru ru uu) (zr_mul w (zr_mul w rv rv vv) rs vs)
    (bp_square_gap w tt uu (an_swap w ut) ty yx)
  obtain ⟨b,rb,mb,_⟩ := field_inverse w ((field_rational w).mpr rm) (aq_live w yx ny nx)
  obtain ⟨r,yb,_⟩ := am_total w ry b
  obtain ⟨_,xr,_⟩ := am_total w rx r
  exact ⟨r,bs_mul w aa rs hy (bs_rat w a ((field_rational w).mp rb)) yb,
    am_move w xr am_refl am_refl (am_rev (am_assoc w (aq_comm w yx rx) yb mb xr))⟩

#print axioms bs_inverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
