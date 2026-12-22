import OPInsideCeiling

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

/-- The entire batch, including any repeated prime hits, is
    bounded by r^(2L) once its length is at most the side and
    its last return is at most 5L. -/
theorem op_inside_batch_bound (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (mm : am_mul Q e o m m l)
    (hh : rc_count Q e o h) (gl : am_mul Q e o h l g)
    (hb : rc_count Q e o b) (prod : OPBatch Q e o b o k u)
    (km : Within Q e o k m) (bk : am_mul Q e o b k x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n)
    (ng : Within Q e o n g) (hr : CountPrime Q e o r) (low : Within Q e o h r)
    (dl : am_mul Q e o d l z) (pow : rpow_at Q e o r z y) : Within Q e o u y := by
  have hk := (op_batch_live w hb (rc_null am_refl) prod).1
  have hx := count_mul w hb hk bk
  have ha := count_mul w hx hx xx
  have hn := rc_succ ha ae
  obtain ⟨s,_,nk,_⟩ := rpow_total w (cd_axis w hn) hk
  obtain ⟨v,_,rm,_⟩ := rpow_total w (cd_axis w hr.1) hm
  have hv := op_period_power_count w hr.1 rm
  obtain ⟨q,hq,vv⟩ := cd_mul w hv hv
  have nq := within_trans w ng (op_inside_ceiling w hm nm mm hh gl hr low rm vv)
  obtain ⟨t,_,dm⟩ := cd_mul w (rc_succ (count_one w) two) hm
  have rt := rpow_add w rm rm ((ri_double w two).mp dm) vv
  obtain ⟨i,_,qm,_⟩ := rpow_total w (cd_axis w hq) hm
  have iy := rpow_congr w (op_iterated_power w rt qm (am_compose w dm mm dl)) pow am_refl am_refl
  obtain ⟨j,_,nm',_⟩ := rpow_total w (cd_axis w hn) hm
  have sj := op_delete_pad w hn (roc_live w ha ae) nk km nm'
  have jy := op_pow_base w hn nm' (rpow_move w qm am_refl am_refl iy) nq
  exact within_trans w (op_batch_ceiling w hb hk prod bk xx ae nk) (within_trans w sj jy)

#print axioms op_inside_batch_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
