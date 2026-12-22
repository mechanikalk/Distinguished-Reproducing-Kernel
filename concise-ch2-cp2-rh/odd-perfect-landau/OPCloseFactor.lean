import OPCloseSum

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

/-- The midpoint identity gives p<x. The cofactor of the larger
    prime L is an odd multiple of p no greater than x. Since x is
    below 3p this cofactor can only be p. -/
theorem op_close_factor {L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hp : CountPrime Q e o p) (hy : rc_count Q e o y) (yp : Smaller Q e o y p)
    (hx : rc_count Q e o x) (dx : CountDvd Q e o d x) (yx : Smaller Q e o y x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b) (pb : CountDvd Q e o p b)
    (ty : am_mul Q e o t y v) (xv : Within Q e o x v)
    (pp : IntrinsicSum Q p p l) (sum : IntrinsicSum Q y x l)
    (hl : CountPrime Q e o L) (xl : Smaller Q e o x L) (lb : CountDvd Q e o L b) :
    am_mul Q e o p L b := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have nx : ¬ SameRow Q x o := fun xo =>
    read_no_back w yx ⟨y,hy,an_swap w ((rc_add_zero w xo).mpr am_refl)⟩
  obtain ⟨j,xj⟩ := (an_group w).reversible.toProbeSum.total x x
  have px := (op_bound w hx hp.1).resolve_left fun xp =>
    read_no_back w yx ((op_shift w xj (an_swap w sum)).mp (op_limit_add w xp xp xj pp))
  obtain ⟨i,hi,_,pi⟩ := px
  have diff : ¬ SameRow Q L p := fun eq =>
    read_no_back w xl ⟨i,hi,(ag_rows w eq am_refl am_refl).mpr pi⟩
  obtain ⟨m,hm,lm⟩ := lb
  have mx := (op_large w hx nx xx ae hl xl hm lm).1
  have pm := (count_euclid w hp hl.1 hm lm pb).resolve_left (op_distinct_free w hl hp diff)
  have ml := aq_comm w lm (cd_axis w hm)
  have odd : ¬ CountDvd Q e o d m := fun dm =>
    am_one_live w (rc_injective w two ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
      ((op_column_omit w hx dx xx ae).1 d hd (cd_self w hd) (cd_trans w dm ⟨L,hl.1,ml⟩)))
  obtain ⟨s,_,tp⟩ := cd_mul w ht hp.1
  have vs := op_growth_three_scale w ht (roc_live w hd three) yp ty tp
  have mp := (hs_row_cases w m p).resolve_right fun ne =>
    read_no_back w vs (within_trans w (op_odd_multiple w two three hp.1 odd pm ne tp)
      (within_trans w mx xv))
  exact am_move w ml mp am_refl am_refl

#print axioms op_close_factor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
