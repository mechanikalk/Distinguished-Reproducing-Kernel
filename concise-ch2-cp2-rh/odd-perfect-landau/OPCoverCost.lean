import OPCoverCube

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

/-- Compare the cube of the cover with the unavailable divisor.
    Cubing once more puts both comparisons on their supplied rows. -/
theorem op_cover_cost (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (lm : am_mul Q e o l m r) (tr : am_mul Q e o t r s) (ts : am_mul Q e o t s b)
    (bh : IntrinsicSum Q b e h) (mk : am_mul Q e o m k n) (hk' : am_mul Q e o h k u)
    (ln : am_mul Q e o l n j) (dj : rpow_at Q e o d j x)
    (hc : rc_count Q e o c) (cx : Within Q e o c x) (ct : rpow_at Q e o c t y)
    (ha : rc_count Q e o a) (cube : rpow_at Q e o a t v)
    (du : rpow_at Q e o d u p) (pv : Within Q e o p v) : Smaller Q e o y a := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hy := op_period_power_count w hc ct
  apply (op_bound w ha hy).resolve_left
  intro ay
  obtain ⟨z,hz,tj⟩ := cd_mul w ht (rpow_count dj)
  obtain ⟨g,_,tz⟩ := cd_mul w ht hz
  have sk := am_compose w tr (am_compose w lm mk ln) tj
  have bk := am_compose w ts sk tz
  have gu : Smaller Q e o g u :=
    ⟨k,hk,nk,ad_right w (an_group w) bh bk am_one_left hk'⟩
  obtain ⟨x',_,xt,_⟩ := rpow_total w (rpow_axis w dj) ht
  obtain ⟨z',_,last,_⟩ := rpow_total w (rpow_axis w xt) ht
  have dz := op_iterated_power w dj xt (aq_comm w tj (cd_axis w (rpow_count dj)))
  have dg := op_iterated_power w dz last (aq_comm w tz (cd_axis w hz))
  have zp := op_pow_rise w hd ⟨e,count_one w,am_one_live w,two⟩ dg du gu
  have ax := within_trans w ay (op_pow_base w hc ct xt cx)
  exact read_no_back w zp (within_trans w pv (op_pow_base w ha cube last ax))

#print axioms op_cover_cost
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
