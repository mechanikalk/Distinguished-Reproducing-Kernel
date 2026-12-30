import BSRow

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

theorem bs_scale (w : rw_marked Q e o f M D P) (rp : ZRational Q e o p)
    (hx : BSRow Q e o a x) (px : am_mul Q e o p x y) : BSRow Q e o a y := by
  obtain ⟨u,v,t,ru,rv,va,ut⟩ := hx
  obtain ⟨m,pu,_⟩ := am_total w (zr_axis w rp) u
  obtain ⟨n,pv,_⟩ := am_total w (zr_axis w rp) v
  obtain ⟨l,pt,_⟩ := am_total w (zr_axis w rp) t
  exact ⟨m,n,l,zr_mul w rp ru pu,zr_mul w rp rv pv,
    am_compose w pv va pt,ag_distrib w ut pu pt px⟩

/-- When a² returns a rational s, multiplication by a sends u + v a to v s + u a. -/
theorem bs_by_gen (w : rw_marked Q e o f M D P)
    (aa : am_mul Q e o a a s) (rs : ZRational Q e o s)
    (hx : BSRow Q e o a x) (ax : am_mul Q e o a x y) : BSRow Q e o a y := by
  obtain ⟨u,v,t,ru,rv,va,ut⟩ := hx
  obtain ⟨m,au,_⟩ := am_total w (ad_axis w aa) u
  obtain ⟨p,vs,_⟩ := am_total w (zr_axis w rv) s
  have ta := am_compose w va aa vs
  have ap := aq_comm w ta (ad_axis w aa)
  exact ⟨p,u,m,zr_mul w rv rs vs,ru,aq_comm w au (zr_axis w ru),
    an_swap w (ag_distrib w ut au ap ax)⟩

theorem bs_mul (w : rw_marked Q e o f M D P)
    (aa : am_mul Q e o a a s) (rs : ZRational Q e o s)
    (hx : BSRow Q e o a x) (hy : BSRow Q e o a y)
    (xy : am_mul Q e o x y z) : BSRow Q e o a z := by
  obtain ⟨u,v,t,ru,rv,va,ut⟩ := hx
  obtain ⟨m,uy,_⟩ := am_total w (zr_axis w ru) y
  obtain ⟨p,ay,_⟩ := am_total w (ad_axis w aa) y
  obtain ⟨l,vp,_⟩ := am_total w (zr_axis w rv) p
  have ty := am_compose w va ay vp
  exact bs_add w (bs_scale w ru hy uy) (bs_scale w rv (bs_by_gen w aa rs hy ay) vp)
    (ad_right w (an_group w) ut uy ty xy)

#print axioms bs_scale
#print axioms bs_by_gen
#print axioms bs_mul
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
