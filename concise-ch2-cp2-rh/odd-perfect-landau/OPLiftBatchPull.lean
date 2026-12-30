import OPLockLine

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

/-- The even root below the mark forces the index after each
    change of step by a multiple of the mark. -/
theorem op_lift_batch_pull (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (dk : am_mul Q e o d k u)
    (hp : CountPrime Q e o p) (up : Smaller Q e o u p)
    (band : OPResidueBand Q e o k j) (dj : am_mul Q e o d j x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n) (pn : CountDvd Q e o p n)
    (df : CongruentCount Q e o p d F)
    (hi : rc_count Q e o i) (ik : Within Q e o i k)
    (fi : am_mul Q e o F i y) (yy : am_mul Q e o y y b)
    (be : IntrinsicSum Q b e s) (ps : CountDvd Q e o p s) : SameRow Q i j := by
  have hd := rc_succ (count_one w) two
  have hx := count_mul w hd band.1 dj
  have dx : CountDvd Q e o d x := ⟨j,band.1,dj⟩
  have odd : ¬ CountDvd Q e o d p := fun dp =>
    am_one_live w (rc_injective w two ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
      ((op_column_omit w hx dx xx ae).1 d hd (cd_self w hd) (cd_trans w dp pn)))
  obtain ⟨r,hr,di⟩ := cd_mul w hd hi
  obtain ⟨c,_,rr⟩ := cd_mul w hr hr
  obtain ⟨v,ce⟩ := (an_group w).reversible.toProbeSum.total c e
  have ry := residue_mul_right w hp.1 hp.2.1 df hi di fi
  have vs := residue_add_right w hp.1 hp.2.1 (residue_mul w hp.1 hp.2.1 ry ry rr yy)
    (count_one w) ce be
  have pv := residue_dvd_transport w hp.1 (residue_symm vs) ps
  have xp := op_limit_strict w hx hp.1 (op_within_mul w hd band.2.2 dj dk) up
  have rp := op_limit_strict w hr hp.1 (op_within_mul w hd ik di dk) up
  obtain ⟨_,_,_,_,_,_,_,_,_,_,only⟩ := op_single_root w two hp odd ⟨x,a,n,hx,xx,ae,pn⟩
  exact (am_cancel w (roc_live w (count_one w) two) di dj).mpr
    (am_trans (only r c v hr ⟨i,hi,di⟩ rp rr ce pv) (am_rev (only x a n hx dx xp xx ae pn)))

#print axioms op_lift_batch_pull
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
