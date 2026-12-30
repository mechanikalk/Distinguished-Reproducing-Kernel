import OPRaiseUniform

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


/-- Two distinct even roots with y < p and y < x ≤ 3y must be
    reflections. Their gap is below 2p and their sum is below 4p. -/
theorem op_close_sum (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (hy : rc_count Q e o y) (dy : CountDvd Q e o d y) (yp : Smaller Q e o y p)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e r) (pr : CountDvd Q e o p r)
    (hx : rc_count Q e o x) (dx : CountDvd Q e o d x) (yx : Smaller Q e o y x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b) (pb : CountDvd Q e o p b)
    (ty : am_mul Q e o t y v) (xv : Within Q e o x v)
    (pp : IntrinsicSum Q p p l) : IntrinsicSum Q y x l := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨k,hk,nk,yk⟩ := yx
  obtain ⟨s,ys⟩ := plus y x
  have hs := count_add w hy hx ys
  obtain ⟨g,hg,dg⟩ := cd_mul w hd hy
  have gg := (ri_double w two).mp dg
  have gv := ad_right w (an_group w) three dg am_one_left ty
  have gl := op_growth_three_scale w hd nd yp dg ((ri_double w two).mpr pp)
  obtain ⟨u,_,yu⟩ := cd_mul w hy hx
  obtain ⟨i,_,yi⟩ := cd_mul w hy hk
  obtain ⟨j,_,xj⟩ := cd_mul w hx hk
  obtain ⟨m,hm,sm⟩ := cd_mul w hs hk
  have ci := ag_distrib w yk yy yi yu
  have uj := ag_distrib w yk (aq_comm w yu (cd_axis w hx)) xj xx
  have ij := ad_right w (an_group w) ys yi xj sm
  have rm := bezout_translate w (az_rotate w ci ij uj) (an_swap w ce) (an_swap w ae)
  have ps := (count_euclid w hp hs hk sm (cd_diff w hp.1 hm pr pb rm)).resolve_right
    fun pk => by
      have dk := cd_diff w hd hk dy dx yk
      have lk := op_twice w hp.1 nk pk (fun kp => odd (cd_move w dk am_refl kp)) pp
      exact read_no_back w gl (within_trans w lk ((op_shift w yk (an_swap w gv)).mp xv))
  obtain ⟨n,hn,dn⟩ := cd_add w dy dx ys
  have pn := (count_euclid w hp hd hn dn ps).resolve_left fun pd => by
    have dp := op_twice w one hp.2.1 ⟨p,hp.1,am_one_left⟩ hp.2.2.1 two
    exact odd (cd_move w (cd_self w hd) am_refl
      (count_bound_antisymm w dp (divisor_within w hp.1 nd pd)))
  have nx : ¬ SameRow Q x o := fun xo => nk (ro_proper w (roc_nonnegative w hy)
    (roc_nonnegative w hk) ((ag_rows w am_refl am_refl xo).mp yk)).2
  have ns : ¬ SameRow Q s o := fun so => nx (ro_proper w (roc_nonnegative w hy)
    (roc_nonnegative w hx) ((ag_rows w am_refl am_refl so).mp ys)).2
  have nn : ¬ SameRow Q n o := fun no => ns ((am_zero w dn).mpr (.inr no))
  obtain ⟨z,_,gz⟩ := cd_mul w hd hg
  have vz := bezout_translate w gg gv ((ri_double w two).mp gz)
  have sz := (op_shift w ys (an_swap w vz)).mpr xv
  have ng := op_limit_cancel w hd nd hn hg dn gz sz
  rcases hs_row_cases w n p with np|ne
  · exact (ag_rows w am_refl am_refl (am_congr w dn ((ri_double w two).mpr pp)
      am_refl np)).mp ys
  exact False.elim (read_no_back w gl (within_trans w (op_twice w hp.1 nn pn ne pp) ng))

#print axioms op_close_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
