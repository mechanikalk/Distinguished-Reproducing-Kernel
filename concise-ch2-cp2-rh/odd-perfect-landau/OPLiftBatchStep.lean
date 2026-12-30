import OPLiftBatchSquare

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

variable {F H L U V W : X}

/-- One selector reads the cofactors for all marks above the
    original scan. The shifted product retains the mark, and
    retains its square exactly at the cofactor's residue. -/
theorem op_lift_batch_step (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (dk : am_mul Q e o d k u)
    (hp : CountPrime Q e o p) (up : Smaller Q e o u p) (pp : am_mul Q e o p p h)
    (band : OPResidueBand Q e o k j) (dj : am_mul Q e o d j x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n)
    (hq : rc_count Q e o q) (pq : am_mul Q e o p q n)
    (hz : rc_count Q e o z) (lock : CongruentCount Q e o h z p)
    (ht : rc_count Q e o t) (zt : am_mul Q e o z t s) (sd : IntrinsicSum Q s d F)
    (prod : OPBatch Q e o F o k V) :
    CountDvd Q e o p V ∧ (CountDvd Q e o h V ↔ CongruentCount Q e o p t q) := by
  have hd := rc_succ (count_one w) two
  have hf := count_add w (count_mul w hz ht zt) hd sd
  obtain ⟨y,hy,py,ye⟩ := op_lock_multiple w hp hz pp lock
  obtain ⟨b,hb,yt⟩ := cd_mul w hy ht
  have pb := op_reassociate w py yt zt
  have df := residue_add_multiple w hd hp.1 hp.2.1 hb pb (an_swap w sd)
  have pn : CountDvd Q e o p n := ⟨q,hq,pq⟩
  obtain ⟨r,hr,fj⟩ := cd_mul w hf band.1
  obtain ⟨c,_,rr⟩ := cd_mul w hr hr
  obtain ⟨v,ce⟩ := (an_group w).reversible.toProbeSum.total c e
  have xr := residue_mul_right w hp.1 hp.2.1 df band.1 dj fj
  have nv := residue_add_right w hp.1 hp.2.1 (residue_mul w hp.1 hp.2.1 xr xr xx rr)
    (count_one w) ae ce
  have vu := op_batch_include w hf (rc_null am_refl) prod band fj
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) r).1 rr ce
  have back := op_lift_batch_square w two hp pp hf prod band fj rr ce
    (fun _ _ _ _ => op_lift_batch_pull w two dk hp up band dj xx ae pn df)
  have lift := op_lift_step w two hp.1 hp.2.1 pp band.1 ((ri_double w two).mp dj) xx ae
    hq pq hb pb sd fj rr ce
  have bt := residue_mul_right w hp.1 hp.2.1 ye ht yt am_one_left
  exact ⟨cd_trans w (residue_dvd_transport w hp.1 nv pn) vu,back.trans (lift.trans
    ⟨residue_trans w hp.1 (residue_symm bt),residue_trans w hp.1 bt⟩)⟩

#print axioms op_lift_batch_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
