import OPGrowthFivePower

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

/-- At half-length 25, compare 10·(10·25)² with 16·(16·64)².
    The latter is (64²)² = 2^24. -/
theorem op_growth_five_base (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e g)
    (gg : am_mul Q e o g g v) (dg : am_mul Q e o d g x)
    (ke : IntrinsicSum Q k e v) (pow : rpow_at Q e o d k y)
    (xv : am_mul Q e o x v m) (mm : am_mul Q e o m m n)
    (xn : am_mul Q e o x n z) : Smaller Q e o z y := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have hg := rc_succ hl five
  have hx := count_mul w hd hg dg
  have hv := count_mul w hg hg gg
  have hm := count_mul w hx hv xv
  obtain ⟨a,ha,ll⟩ := cd_mul w hl hl
  obtain ⟨b,hb,la⟩ := cd_mul w hl ha
  obtain ⟨i,hi,dl⟩ := cd_mul w hd hl
  have di := op_reassociate w (op_four w two three four) dl ll
  have gi : Smaller Q e o g i := ⟨t,ht,roc_live w hd three,
    bezout_translate w (an_swap w four) five ((ri_double w two).mp dl)⟩
  have xa := op_growth_three_scale w hd nd gi dg di
  obtain ⟨j,hj,gj⟩ := cd_mul w hg hx
  have vv := ag_distrib w ((ri_double w two).mp dg) gg gg gj
  obtain ⟨r,hr,_,jr⟩ := op_growth_three_fifty w two three four five dg gj ll la
  have vb := within_trans w (show Within Q e o v j from ⟨v,hv,vv⟩) ⟨r,hr,jr⟩
  obtain ⟨q,hq,ab⟩ := cd_mul w ha hb
  obtain ⟨r',hr',_,xr⟩ := id xa
  have mq := op_mul_limits w ha hv ⟨r',hr',xr⟩ vb xv ab
  obtain ⟨u,hu,qq⟩ := cd_mul w hq hq
  have nu := op_mul_limits w hq hm mq mq mm qq
  obtain ⟨c,hc,bb⟩ := cd_mul w hb hb
  obtain ⟨s,_,cc⟩ := cd_mul w hc hc
  have lq := op_reassociate w la ab bb
  obtain ⟨s',_,au⟩ := cd_mul w ha hu
  have sy := rpow_congr w (op_growth_five_power w two three four five gg ke ll la bb cc)
    pow am_refl am_refl
  have eq := am_congr w (aq_quad w ll qq lq lq au) cc am_refl am_refl
  have ay := am_move w au am_refl am_refl (am_trans eq sy)
  have hm' := aq_live w xv (aq_live w dg nd (roc_live w hl five))
    (aq_live w gg (roc_live w hl five) (roc_live w hl five))
  have hn := count_mul w hm hm mm
  obtain ⟨v',_,an⟩ := cd_mul w ha hn
  have gap := op_growth_three_scale w hn (aq_live w mm hm' hm') xa
    (aq_comm w xn (cd_axis w hn)) (aq_comm w an (cd_axis w hn))
  exact (op_bound w (count_mul w ha hu ay) (count_mul w hx hn xn)).resolve_left
    (fun yz => read_no_back w gap (within_trans w (op_within_mul w ha nu an ay) yz))

#print axioms op_growth_five_base
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
