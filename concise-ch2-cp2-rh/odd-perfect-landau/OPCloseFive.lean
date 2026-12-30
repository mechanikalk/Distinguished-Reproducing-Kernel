import OPCloseFactor

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}


/-- If y + x = p + p and x ≤ 3y, the midpoint p is at most twice y. -/
theorem op_close_half (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hp : rc_count Q e o p) (hy : rc_count Q e o y)
    (pp : IntrinsicSum Q p p i) (sum : IntrinsicSum Q y x i)
    (ty : am_mul Q e o t y v) (xv : Within Q e o x v)
    (dg : am_mul Q e o d y g) : Within Q e o p g := by
  have one := count_one w
  have hd := rc_succ one two
  have hg := count_mul w hd hy dg
  have gg := (ri_double w two).mp dg
  have gv := ad_right w (an_group w) three dg am_one_left ty
  obtain ⟨z,_,gz⟩ := cd_mul w hd hg
  have vz := bezout_translate w gg gv ((ri_double w two).mp gz)
  exact op_limit_cancel w hd (roc_live w one two) hp hg ((ri_double w two).mpr pp) gz
    ((op_shift w sum (an_swap w vz)).mpr xv)

/-- The even root below five is two. The midpoint bound would
    place five at or below four. -/
theorem op_close_five {F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (hp : CountPrime Q e o p) (hy : rc_count Q e o y) (dy : CountDvd Q e o d y)
    (yp : Smaller Q e o y p) (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e r)
    (pr : CountDvd Q e o p r) (pp : IntrinsicSum Q p p i) (sum : IntrinsicSum Q y x i)
    (ty : am_mul Q e o t y v) (xv : Within Q e o x v) : ¬ CountDvd Q e o F p := by
  intro fp
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hf := op_five_prime w two three four five
  have pf := (hs_row_cases w p F).resolve_right fun ne => op_distinct_free w hp hf ne fp
  have lp : IntrinsicSum Q l e p := (ag_rows w am_refl am_refl pf).mpr five
  have dp : Smaller Q e o d p :=
    ⟨t,ht,roc_live w hd three,az_rotate w (az_rotate w three two four) three lp⟩
  have odd : ¬ CountDvd Q e o d p := fun hit =>
    am_one_live w (rc_injective w two ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
      ((op_column_omit w hy dy yy ce).1 d hd (cd_self w hd) (cd_trans w hit pr)))
  obtain ⟨_,_,_,_,_,_,_,_,_,_,only⟩ := op_single_root w two hp odd ⟨y,c,r,hy,yy,ce,pr⟩
  have dd := op_four w two three four
  have yd := am_trans (only y c r hy dy yp yy ce pr)
    (am_rev (only d l p hd (cd_self w hd) dp dd lp (cd_self w hp.1)))
  have pl := op_close_half w two three hp.1 hy pp sum ty xv
    (am_move w dd am_refl (am_rev yd) am_refl)
  exact read_no_back w ⟨e,one,am_one_live w,lp⟩ pl

#print axioms op_close_half
#print axioms op_close_five
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
