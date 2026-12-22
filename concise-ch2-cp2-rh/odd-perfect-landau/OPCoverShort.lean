import OPCoverEndpoint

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

/-- The shorter scan can carry a second factor no larger than
    v^h. Together they cost at most v^(2h), and 2g³ is below g⁴. -/
theorem op_cover_short (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o)
    (dg : Smaller Q e o d g) (gg : am_mul Q e o g g z) (zz : am_mul Q e o z z t)
    (gz : am_mul Q e o g z q) (th : am_mul Q e o t h m)
    (dy : am_mul Q e o d h y) (yy : am_mul Q e o y y k)
    (ke : IntrinsicSum Q k e n) (gv : rpow_at Q e o g g v) (nv : Within Q e o n v)
    (short : OPBatch Q e o d o h s) (he : rc_count Q e o i)
    (vh : rpow_at Q e o v h b) (ev : Within Q e o i b)
    (se : am_mul Q e o s i c) (sz : rpow_at Q e o c z u)
    (gm : rpow_at Q e o g m r) : Smaller Q e o u r := by
  have hd := rc_succ (count_one w) two
  have hy := count_mul w hd hh dy
  have hn := rc_succ (count_mul w hy hy yy) ke
  have hg := rpow_count gv
  have hz := count_mul w hg hg gg
  have hq := count_mul w hg hz gz
  have big := read_smaller_back w two dg
  have ng := op_pow_positive w big
  have nq := aq_live w gz ng (aq_live w gg ng ng)
  have hb := op_period_power_count w (op_period_power_count w hg gv) vh
  have hs := (op_batch_live w hd (rc_null am_refl) short).2.1
  have hc := count_mul w hs he se
  obtain ⟨f',_,nf,_⟩ := rpow_total w (cd_axis w hn) hh
  have sb := within_trans w (op_batch_ceiling w hd hh short dy yy ke nf)
    (op_pow_base w hn nf vh nv)
  obtain ⟨x,_,sx⟩ := cd_mul w hs hb
  obtain ⟨a,ha,bb⟩ := cd_mul w hb hb
  have ca := within_trans w (op_within_mul w hs ev se sx)
    (op_within_mul w hb sb (aq_comm w sx (cd_axis w hb)) bb)
  have va := rpow_add w vh vh ((ri_double w two).mp dy) bb
  obtain ⟨p,_,ap,_⟩ := rpow_total w (cd_axis w ha) hz
  have up := op_pow_base w hc sz ap ca
  obtain ⟨j,hj,zy⟩ := cd_mul w hz hy
  obtain ⟨l,_,gj⟩ := cd_mul w hg hj
  have qy := am_compose w gz zy gj
  obtain ⟨D',_,qd⟩ := cd_mul w hq hd
  have Dh := am_compose w qd dy qy
  have Dt := op_growth_three_scale w hq nq dg qd
    (aq_comm w (op_reassociate w gg gz zz) (cd_axis w hq))
  have lm := op_growth_three_scale w hh nh Dt
    (aq_comm w Dh (cd_axis w hh)) (aq_comm w th (cd_axis w hh))
  have gp := op_iterated_power w gv (op_iterated_power w va ap (aq_comm w zy (cd_axis w hy))) gj
  have pr := op_pow_rise w hg big gp gm lm
  exact (op_bound w (op_period_power_count w hg gm) (op_period_power_count w hc sz)).resolve_left
    (fun ru => read_no_back w pr (within_trans w ru up))

#print axioms op_cover_short
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
