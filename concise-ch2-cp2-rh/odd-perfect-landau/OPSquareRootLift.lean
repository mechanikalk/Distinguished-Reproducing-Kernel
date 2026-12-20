import OPPowerHistory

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

/-- If s = y²+1 = 2h and u = yh, then (y+u)²+1 = s²+u².
    The two cross terms add up to y²s. -/
theorem op_square_root_step (w : rw_marked Q e o f M D P)
    (hy : rc_count Q e o y) (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e s)
    (hh : rc_count Q e o h) (dbl : IntrinsicSum Q h h s) (yh : am_mul Q e o y h u)
    (yu : IntrinsicSum Q y u z) (zz : am_mul Q e o z z k) (ke : IntrinsicSum Q k e v)
    (ss : am_mul Q e o s s m) (uu : am_mul Q e o u u l) : IntrinsicSum Q m l v := by
  have law := an_group w
  have hu := count_mul w hy hh yh
  have hz := count_add w hy hu yu
  have hc := count_mul w hy hy yy
  obtain ⟨t,_,yt⟩ := cd_mul w hy hu
  obtain ⟨i,_,zy⟩ := cd_mul w hz hy
  obtain ⟨j,_,zu⟩ := cd_mul w hz hu
  obtain ⟨n,_,cs⟩ := cd_mul w hc (rc_succ hc ce)
  have ct := ad_right w law yu yy (aq_comm w yt (cd_axis w hu)) zy
  have tl := ad_right w law yu yt uu zu
  have ij := ag_distrib w yu zy zu zz
  have ch := am_compose w yy yh yt
  have tt := ag_distrib w dbl ch ch cs
  have ns := ad_right w law ce cs am_one_left ss
  obtain ⟨g,cn⟩ := law.reversible.toProbeSum.total c n
  have it := bezout_translate w tt ct cn
  have gl := bezout_translate w tl it ij
  have ge := bezout_translate w ce (an_swap w cn) ns
  exact bezout_translate w gl (an_swap w ge) (an_swap w ke)

/-- Reflect an even root below p to obtain an odd root y. Both
    s = y²+1 and its half are divisible by p, so the new norm is
    a sum of two multiples of p². -/
theorem op_square_root_lift (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (root : TurnRoot Q e o p) (pp : am_mul Q e o p p q) : TurnRoot Q e o q := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  obtain ⟨x,a,b,hx,_,dx,⟨y,hy,_,xy⟩,xx,ae,pb⟩ := op_even_root w two hp odd root
  have oy : ¬ CountDvd Q e o d y := fun dy => odd (cd_add w dx dy xy)
  obtain ⟨c,hc,yy⟩ := cd_mul w hy hy
  obtain ⟨s,ce⟩ := plus c e
  have hs := rc_succ hc ce
  have ps := op_mirror w hp.1 hx hy xy xx ae yy ce pb
  obtain ⟨h,hh,dh⟩ := (op_square_odd w two hy oy yy ce).1
  have hd := rc_succ (count_one w) two
  have pd : CountPrime Q e o d :=
    ⟨hd,roc_live w (count_one w) two,fun de => am_one_live w (rc_injective w two
      (law.reversible.toProbeSum.zero (ra_origin w) e).1 de),fun _ _ hi hj => factor_two w hi hj two⟩
  have ph := op_peel w pd hh dh hp.1 odd ps
  obtain ⟨u,hu,yh⟩ := cd_mul w hy hh
  have pu := cd_trans w ph ⟨y,hy,aq_comm w yh (cd_axis w hh)⟩
  obtain ⟨z,yu⟩ := plus y u
  have hz := count_add w hy hu yu
  obtain ⟨k,_,zz⟩ := cd_mul w hz hz
  obtain ⟨v,ke⟩ := plus k e
  obtain ⟨m,_,ss⟩ := cd_mul w hs hs
  obtain ⟨l,_,uu⟩ := cd_mul w hu hu
  have ml := op_square_root_step w hy yy ce hh ((ri_double w two).mp dh) yh yu zz ke ss uu
  exact ⟨z,k,v,hz,zz,ke,cd_add w (op_pair_dvd w hp.1 hs ps ps pp ss)
    (op_pair_dvd w hp.1 hu pu pu pp uu) ml⟩

#print axioms op_square_root_step
#print axioms op_square_root_lift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
