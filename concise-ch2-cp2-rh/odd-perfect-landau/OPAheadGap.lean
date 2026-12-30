import OPAheadLandau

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


/-- A common prime of two norms divides the positive gap or
    the sum of the inputs. In the second case it divides k²+4,
    since k+2x equals the sum. Neither case requires parity. -/
theorem op_ahead_gap (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (ha : CountPrime Q e o a)
    (hx : rc_count Q e o x) (hz : rc_count Q e o z)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) (xk : IntrinsicSum Q x k z)
    (xx : am_mul Q e o x x b) (be : IntrinsicSum Q b e n) (an : CountDvd Q e o a n)
    (zz : am_mul Q e o z z c) (ce : IntrinsicSum Q c e r) (ar : CountDvd Q e o a r)
    (kk : am_mul Q e o k k g) (gl : IntrinsicSum Q g l m) : Within Q e o a m := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  have hl := rc_succ (rc_succ hd three) four
  have hg := count_mul w hk hk kk
  have ng := aq_live w kk nk nk
  obtain ⟨s,zx⟩ := plus z x
  have hs := count_add w hz hx zx
  obtain ⟨u,hu,ks⟩ := cd_mul w hk hs
  have bu := op_gap_difference w hx hk hz xk zx xx ks zz
  have nu := bezout_translate w bu (an_swap w be) (an_swap w ce)
  rcases count_euclid w ha hk hs ks (cd_diff w ha.1 hu an ar nu) with ak|as'
  · have kg := divisor_within w hk ng ⟨k,hk,kk⟩
    exact within_trans w (divisor_within w ha.1 nk ak) (within_trans w kg ⟨l,hl,gl⟩)
  obtain ⟨y,hy,dx⟩ := cd_mul w hd hx
  have yk := bezout_translate w xk ((ri_double w two).mp dx) (an_swap w zx)
  have hb := count_mul w hx hx xx
  have hn := rc_succ hb be
  obtain ⟨i,_,lb⟩ := cd_mul w hl hb
  obtain ⟨j,_,ln⟩ := cd_mul w hl hn
  have yy := aq_quad w (op_four w two three four) xx dx dx lb
  have il := ag_distrib w be lb (am_one_right w (cd_axis w hl)) ln
  have aj := cd_trans w an ⟨l,hl,aq_comm w ln (cd_axis w hn)⟩
  obtain ⟨v,_,yv⟩ := cd_mul w hy hk
  obtain ⟨p,_,sy⟩ := cd_mul w hs hy
  have iv := ad_right w law yk yy (aq_comm w yv (cd_axis w hk)) sy
  have vg := ad_right w law yk yv kk (aq_comm w ks (cd_axis w hs))
  obtain ⟨q,ju⟩ := plus j u
  have pm := raq_medial w il vg iv (an_swap w gl) ju
  have ap := cd_trans w as' ⟨y,hy,sy⟩
  have au := cd_trans w as' ⟨k,hk,aq_comm w ks (cd_axis w hs)⟩
  have am := cd_diff w ha.1 (count_add w hg hl gl) ap (cd_add w aj au ju) pm
  have nm : ¬ SameRow Q m o := fun mo => ng (ro_proper w (roc_nonnegative w hg)
    (roc_nonnegative w hl) ((ag_rows w am_refl am_refl mo).mp gl)).1
  exact divisor_within w ha.1 nm am

#print axioms op_ahead_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
