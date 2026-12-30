import OPPowerClass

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

/-- For x = y³ with y above one, the norm x²+1 has two nonunit
    factors. Writing t = y², the factors are t+1 and t(t−1)+1. -/
theorem op_cube_norm (w : rw_marked Q e o f M D P)
    (hy : rc_count Q e o y) (ny : ¬ SameRow Q y o) (ye : ¬ SameRow Q y e)
    (yy : am_mul Q e o y y t) (yt : am_mul Q e o y t x)
    (xx : am_mul Q e o x x u) (ue : IntrinsicSum Q u e b) : ¬ CountPrime Q e o b := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have zero := (law.reversible.toProbeSum.zero (ra_origin w) e).1
  have ht := count_mul w hy hy yy
  have nt := aq_live w yy ny ny
  obtain ⟨h,hh,he⟩ := (rc_cases ht).resolve_left nt
  have nh : ¬ SameRow Q h o := by
    intro ho
    have te := am_rev ((rc_add_zero w ho).mp (an_swap w he))
    exact ye (factor_one w hy hy (am_move w yy am_refl am_refl te)).1
  obtain ⟨a,ha,tt⟩ := cd_mul w ht ht
  obtain ⟨r,_,ta⟩ := cd_mul w ht ha
  have tu := am_move w ta am_refl am_refl (am_congr w (aq_quad w yy tt yt yt ta) xx am_refl am_refl)
  obtain ⟨z,hz,th⟩ := cd_mul w ht hh
  obtain ⟨c,te⟩ := plus t e
  obtain ⟨s,ze⟩ := plus z e
  obtain ⟨i,_,tz⟩ := cd_mul w ht hz
  obtain ⟨j,_,ts⟩ := cd_mul w ht (rc_succ hz ze)
  have unit := am_one_right w (cd_axis w ht)
  have zt := ag_distrib w he th unit tt
  have it := ag_distrib w ze tz unit ts
  have ia := ag_distrib w zt tz tt tu
  have jz := bezout_translate w (an_swap w zt) it ia
  have js := az_rotate w jz ze ue
  obtain ⟨v,_,cs⟩ := cd_mul w (rc_succ ht te) (rc_succ hz ze)
  have vb := law.single (ad_right w law te ts am_one_left cs) js
  intro prime
  exact (prime.2.2.2 c s (rc_succ ht te) (rc_succ hz ze)
    (am_move w cs am_refl am_refl vb)).elim
    (fun ce => nt (rc_injective w te zero ce))
    (fun se => aq_live w th nt nh (rc_injective w ze zero se))

/-- Starting at two, double the index each time the bound advances
    by one. A positive gap survives every step. -/
theorem op_cube_norm_index (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hm : rc_count Q e o m) :
    ∃ k r, rpow_at Q e o d k r ∧ rc_count Q e o r ∧ (¬ SameRow Q r o) ∧
      CountDvd Q e o d r ∧ Smaller Q e o m r := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  refine rc_induct hm (fun i => ∃ k r, rpow_at Q e o d k r ∧ rc_count Q e o r ∧
    (¬ SameRow Q r o) ∧ CountDvd Q e o d r ∧ Smaller Q e o i r) ?_ ?_
  · intro i io
    exact ⟨e,d,rpow_one w (cd_axis w hd),hd,nd,cd_self w hd,d,hd,nd,
      (ag_rows w (am_rev io) am_refl am_refl).mp
        ((an_group w).reversible.toProbeSum.zero (ra_origin w) d).1⟩
  rintro i j _ ⟨k,r,pow,hr,nr,_,g,hg,ng,ig⟩ ij
  obtain ⟨l,kl⟩ := plus k e
  obtain ⟨s,hs,dr⟩ := cd_mul w hd hr
  obtain ⟨h,hh,he⟩ := (rc_cases hg).resolve_left ng
  have jh := bezout_translate w (an_swap w he) ij ig
  obtain ⟨v,add⟩ := plus h r
  have nv : ¬ SameRow Q v o := fun vo => nr
    (ro_proper w (roc_nonnegative w hh) (roc_nonnegative w hr)
      ((ag_rows w am_refl am_refl vo).mp add)).2
  exact ⟨l,s,rpow_succ pow kl dr,hs,aq_live w dr nd nr,⟨r,hr,dr⟩,
    v,count_add w hh hr add,nv,az_rotate w jh add ((ri_double w two).mp dr)⟩

#print axioms op_cube_norm
#print axioms op_cube_norm_index
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
