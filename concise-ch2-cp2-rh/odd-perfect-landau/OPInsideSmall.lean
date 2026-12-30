import OPInsideLandau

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

variable {G : X → X → Prop} {W : X}

/-- For a mark above eight times the number of positions, the
    small grid sees precisely the cofactor of the same return. -/
theorem op_inside_small (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (dd : IntrinsicSum Q d d r)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (mm : am_mul Q e o m m k)
    (run : OPGridRun Q e o (OPGridDist Q e o m) k G W)
    (hW : rc_count Q e o W) (nW : ¬ SameRow Q W o)
    (band : OPResidueBand Q e o k j) (dj : am_mul Q e o d j x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n)
    (hp : CountPrime Q e o p) (hq : rc_count Q e o q) (pq : am_mul Q e o p q n)
    (dk : am_mul Q e o d k u) (ru : am_mul Q e o r u v) (vp : Smaller Q e o v p)
    (rq : am_mul Q e o r q y) (yx : Within Q e o y x) :
    Within Q e o m x ∧ (¬ CountDvd Q e o p W) ∧ CountGCD Q e o W n q := by
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have hx := count_mul w hd band.1 dj
  have nx := aq_live w dj nd band.2.1
  have hn := count_mul w hx hx xx
  have nn := roc_live w hn ae
  have nq : ¬ SameRow Q q o := fun qo => nn ((am_zero w pq).mpr (.inr qo))
  have hk := count_mul w hm hm mm
  have hu := count_mul w hd hk dk
  have nu := aq_live w dk nd (aq_live w mm nm nm)
  have nr : ¬ SameRow Q r o := aq_live w ((ri_double w two).mpr dd) nd nd
  have uv := divisor_within w hu (aq_live w ru nr nu)
    ⟨r,count_add w hd hd dd,aq_comm w ru (cd_axis w hu)⟩
  have miss := op_cell_miss w hm mm ((ri_double w two).mp dk) run hp
    (op_limit_strict w hu hp.1 uv vp)
  have mx := (op_bound w hm hx).resolve_right fun xm =>
    miss (cd_trans w ⟨q,hq,pq⟩ (op_cell_prior w hm mm run hx nx xm xx ae))
  obtain ⟨b,hb,dq⟩ := cd_mul w hd hq
  have dy := op_reassociate w ((ri_double w two).mpr dd) dq rq
  have bk := op_limit_cancel w hd nd hb hk dy dk
    (within_trans w yx (op_within_mul w hd band.2.2 dj dk))
  have odd : ¬ CountDvd Q e o d n := fun dn =>
    am_one_live w (rc_injective w two ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
      ((op_column_omit w hx ⟨j,band.1,dj⟩ xx ae).1 d hd (cd_self w hd) dn))
  obtain ⟨t,_,qu,_⟩ := rpow_total w (cd_axis w hq) hu
  have qp := aq_comm w pq (cd_axis w hq)
  have tw := op_cell_absorb w two hm nm run hW nW hx xx ae odd hq ⟨p,hp.1,qp⟩
    ((ri_double w two).mp dq) bk dk qu
  have qw := cd_trans w (op_cell_base w hq nu qu) tw
  exact ⟨mx,miss,op_cofactor_gcd w hW hq nq qw hp.1 qp
    (op_image_coprime w hp.1 ((count_image_prime w hp.1 hp.2.1).mp hp) miss)⟩

#print axioms op_inside_small
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
