import OPPrimeScaleStep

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

/-- Iterate the cubic comparison from length 25.
    At j = k+1 it gives 4j³ < 2^k. -/
theorem op_prime_scale_double (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e g)
    (gg : am_mul Q e o g g v) (ke : IntrinsicSum Q k e j)
    (pow : rpow_at Q e o d k y) (ll : am_mul Q e o j j m)
    (cube : am_mul Q e o j m n) (lc : am_mul Q e o l n z)
    (big : Within Q e o v j) : Smaller Q e o z y := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hg := op_five_prime w two three four five
  have hl := rc_succ ht four
  have nd := roc_live w one two
  have tg : Smaller Q e o t g := ⟨d,hd,roc_live w one two,az_rotate w four two five⟩
  have gv := divisor_within w hg.1 (aq_live w gg hg.2.1 hg.2.1)
    (show CountDvd Q e o g v from ⟨g,hg.1,gg⟩)
  refine rpow_induct pow (fun i u => ∀ j m n z, IntrinsicSum Q i e j →
    am_mul Q e o j j m → am_mul Q e o j m n → am_mul Q e o l n z →
    Within Q e o v j → Smaller Q e o z u) ?_ ?_ j m n z ke ll cube lc big
  · intro i u io _ j' _ _ _ ie _ _ _ vj
    have ej := (rc_add_zero w io).mp (an_swap w ie)
    have jt : Within Q e o j' t := ⟨d,hd,(ag_rows w ej am_refl am_refl).mp (an_swap w three)⟩
    exact (read_no_back w tg (within_trans w gv (within_trans w vj jt))).elim
  intro i k' u y' prev ih ik dy j' m' n' z' kj xm square prod vj
  obtain ⟨a,ha,va⟩ := vj
  rcases rc_cases ha with ao|⟨r,hr,re⟩
  · have same := (rc_add_zero w ao).mp va
    exact op_prime_scale_base w two three four five gg
      ((ag_rows w am_refl am_refl (am_rev same)).mp kj)
      (am_move w xm (am_rev same) (am_rev same) am_refl)
      (am_move w square (am_rev same) am_refl am_refl) prod (rpow_succ prev ik dy)
  have hk := rc_succ (rpow_count prev) ik
  obtain ⟨s,vr⟩ := (an_group w).reversible.toProbeSum.total v r
  have sk := rc_injective w (bezout_translate w re vr va) kj am_refl
  have vk : Within Q e o v k' := ⟨r,hr,(ag_rows w am_refl am_refl sk).mp vr⟩
  obtain ⟨b,hb,kk⟩ := cd_mul w hk hk
  obtain ⟨c,hc,kb⟩ := cd_mul w hk hb
  obtain ⟨p,_,pc⟩ := cd_mul w hl hc
  obtain ⟨v',hv',dc⟩ := cd_mul w hd hc
  obtain ⟨q,_,lv⟩ := cd_mul w hl hv'
  have high := op_prime_scale_step w two three four five gg hk vk kj kk kb xm square dc
  have dp := (ri_double w two).mpr (ag_distrib w ((ri_double w two).mp dc) pc pc lv)
  have qy := op_growth_three_scale w hd nd (ih k' b c p ik kk kb pc vk) dp dy
  have hj := rc_succ hk kj
  have hn := count_mul w hj (count_mul w hj hj xm) square
  exact op_limit_strict w (count_mul w hl hn prod) (op_period_power_count w hd (rpow_succ prev ik dy))
    (op_within_mul w hl high prod lv) qy

#print axioms op_prime_scale_double
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
