import OPManyRaise

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The part of the factorial missing from the entire column
    dominates the cube of the common multiple even after the
    prescribed deletions are included. -/
theorem op_many_price {E U Y G H Z : X} (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (sq : am_mul Q e o n n b) (self : rpow_at Q e o b b x)
    (hg : rc_count Q e o g) (gb : rpow_at Q e o g b z)
    (ha : rc_count Q e o a) (at' : rpow_at Q e o a t v) (vz : am_mul Q e o v z r)
    (xr : Within Q e o x r)
    (hY : rc_count Q e o Y) (yt : rpow_at Q e o Y t G) (gt : rpow_at Q e o G t H)
    (gh : am_mul Q e o H g Z) (zn : Smaller Q e o Z n)
    (yb : rpow_at Q e o Y b y) (hc : rc_count Q e o c) (cy : Within Q e o c y)
    (ct : rpow_at Q e o c t u) (hE : rc_count Q e o E) (et : rpow_at Q e o E t i)
    (nb : rpow_at Q e o n b j) (ij : Within Q e o i j)
    (ue : am_mul Q e o u E U) : Smaller Q e o U a := by
  have hb := count_mul w hn hn sq
  have hu := op_period_power_count w hc ct
  have hG := op_period_power_count w hY yt
  have hH := op_period_power_count w hG gt
  have hZ := count_mul w hH hg gh
  apply (op_bound w ha (count_mul w hu hE ue)).resolve_left
  intro au
  obtain ⟨p,_,pt,_⟩ := rpow_total w (cd_axis w hu) ht
  obtain ⟨q,_,qt,_⟩ := rpow_total w (rpow_axis w yb) ht
  obtain ⟨s,_,st,_⟩ := rpow_total w (rpow_axis w qt) ht
  have back := op_many_raise w hG (op_many_raise w hY yb qt yt) st gt
  have ps := op_pow_base w hu pt st (op_pow_base w hc ct qt cy)
  obtain ⟨m,_,pi⟩ := cd_mul w (op_period_power_count w hu pt) (op_period_power_count w hE et)
  have vm := op_pow_base w ha at' ((rpow_product w ue pt et).mpr pi) au
  obtain ⟨k,hk,sj⟩ := cd_mul w (op_period_power_count w hH back) (op_period_power_count w hn nb)
  have pk' := op_mul_limits w (op_period_power_count w hH back) (op_period_power_count w hE et)
    ps ij pi sj
  obtain ⟨l,_,kz⟩ := cd_mul w hk (op_period_power_count w hg gb)
  have xl := within_trans w xr (op_within_mul w (op_period_power_count w hg gb)
    (within_trans w vm pk') (aq_comm w vz (cd_axis w (op_period_power_count w hg gb)))
    (aq_comm w kz (cd_axis w (op_period_power_count w hg gb))))
  obtain ⟨p',_,nh⟩ := cd_mul w hn hH
  obtain ⟨q',hq,pg⟩ := cd_mul w (count_mul w hn hH nh) hg
  have power := (rpow_product w pg
    ((rpow_product w nh nb back).mpr (aq_comm w sj (cd_axis w (op_period_power_count w hn nb)))) gb).mpr kz
  have le := op_grid_cancel w hb hq hb (aq_live w sq nn nn) self power xl
  exact read_no_back w zn (op_limit_cancel w hn nn hn hZ sq (op_reassociate w nh gh pg) le)

#print axioms op_many_price
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
