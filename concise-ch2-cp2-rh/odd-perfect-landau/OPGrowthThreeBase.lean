import OPThirdRepeat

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

/-- Multiplication by a positive count preserves a nonzero gap. -/
theorem op_growth_three_scale (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o)
    (xy : Smaller Q e o x y) (hx : am_mul Q e o h x a)
    (hy : am_mul Q e o h y b) : Smaller Q e o a b := by
  obtain ⟨g,hg,ng,xg⟩ := xy
  obtain ⟨i,hi,prod⟩ := cd_mul w hh hg
  exact ⟨i,hi,aq_live w prod nh ng,ag_distrib w xg hx prod hy⟩

/-- Compare 5·10 with 5·12, then 4·15 with 4·16.
    The last gap comes from the shared summand 3·4. -/
theorem op_growth_three_fifty (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e m)
    (dm : am_mul Q e o d m x) (mx : am_mul Q e o m x a)
    (ll : am_mul Q e o l l y) (ly : am_mul Q e o l y b) :
    Smaller Q e o a b := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have hm := rc_succ hl five
  obtain ⟨i,hi,dt⟩ := cd_mul w hd ht
  have mi := bezout_translate w three (az_rotate w four two five) ((ri_double w two).mp dt)
  obtain ⟨q,_,di⟩ := cd_mul w hd hi
  have lt := am_compose w (op_four w two three four) dt di
  have tl := aq_comm w lt (cd_axis w ht)
  have xq := op_within_mul w hd ⟨e,one,mi⟩ dm di
  obtain ⟨z,hz,tm⟩ := cd_mul w ht hm
  have qt := ag_distrib w five tl (am_one_right w (cd_axis w ht)) tm
  have ql := ad_right w (an_group w) four tl am_one_left ll
  have zy : Smaller Q e o z y := ⟨e,one,am_one_live w,bezout_translate w four qt ql⟩
  obtain ⟨v,_,lz⟩ := cd_mul w hl hz
  have mq := aq_comm w (am_compose w lt tm lz) (cd_axis w hm)
  have av := op_within_mul w hm xq mx mq
  have vb := op_growth_three_scale w hl (roc_live w ht four) zy lz ly
  have ha := count_mul w hm (count_mul w hd hm dm) mx
  have hb := count_mul w hl (count_mul w hl hl ll) ly
  exact (op_bound w hb ha).resolve_left (fun ba => read_no_back w vb (within_trans w ba av))

/-- At k = 5 the length is six. The left side is 18·36,
    bounded by 20·40 = 16·50, below 16·64 = 4^5. -/
theorem op_growth_three_base (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e m)
    (tt : am_mul Q e o t t u) (du : am_mul Q e o d u g)
    (pow : rpow_at Q e o l m a) (six : IntrinsicSum Q m e j)
    (jj : am_mul Q e o j j r) (gr : am_mul Q e o g r s) :
    Smaller Q e o s a := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have hm := rc_succ hl five
  have hj := rc_succ hm six
  have hg := count_mul w hd (count_mul w ht ht tt) du
  have hr := count_mul w hj hj jj
  have dt := (ri_double w two).mpr (az_rotate w (az_rotate w four two five) three six)
  have tj := aq_comm w (am_compose w dt tt du) (cd_axis w ht)
  have dg := op_reassociate w dt tj jj
  obtain ⟨q,_,tm⟩ := cd_mul w ht hm
  obtain ⟨h,hh,lm⟩ := cd_mul w hl hm
  have qt := ag_distrib w six tm (am_one_right w (cd_axis w ht)) tj
  have qm := ad_right w (an_group w) four tm am_one_left lm
  have gh := (op_shift w qt qm).mpr ⟨d,hd,az_rotate w four two five⟩
  obtain ⟨x,hx,dm⟩ := cd_mul w hd hm
  obtain ⟨v,_,lx⟩ := cd_mul w hl hx
  have dh := (ri_double w two).mpr (ag_distrib w ((ri_double w two).mp dm) lm lm lx)
  have rv := op_within_mul w hd gh dg dh
  obtain ⟨y,hy,ll⟩ := cd_mul w hl hl
  obtain ⟨b,hb,ly⟩ := cd_mul w hl hy
  obtain ⟨c,hc,mx⟩ := cd_mul w hm hx
  have cb := op_growth_three_fifty w two three four five dm mx ll ly
  have sq := rpow_succ (rpow_one w (cd_axis w hl)) two ll
  have cube := rpow_succ sq three ly
  have yb := (rpow_add_iff w sq cube (an_swap w (az_rotate w four two five))).mp pow
  obtain ⟨n,_,yc⟩ := cd_mul w hy hc
  have nl := roc_live w ht four
  have na := op_growth_three_scale w hy (aq_live w ll nl nl) cb yc yb
  have hv := aq_quad w ll mx lm lx yc
  obtain ⟨i,_,prod⟩ := cd_mul w hh hr
  have sn := op_target_bound w hr gh gr prod (op_within_mul w hh rv prod hv)
  exact (op_bound w (count_mul w hy hb yb) (count_mul w hg hr gr)).resolve_left
    (fun back => read_no_back w na (within_trans w back sn))

#print axioms op_growth_three_scale
#print axioms op_growth_three_fifty
#print axioms op_growth_three_base
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
