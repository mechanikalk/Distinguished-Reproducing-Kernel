import OPOrderedLegs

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

/-- The cross product (ac)(bd) = (ad)(bc) occurs twice in both
    expansions. The difference ac−bd is given by the sum bd+u=ac. -/
theorem op_compose_legs (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (hc : rc_count Q e o c) (hd : rc_count Q e o d)
    (aa : am_mul Q e o a a x) (bb : am_mul Q e o b b y) (xy : IntrinsicSum Q x y p)
    (cc : am_mul Q e o c c g) (dd : am_mul Q e o d d h) (gh : IntrinsicSum Q g h q)
    (pq : am_mul Q e o p q n) (ac : am_mul Q e o a c j) (bd : am_mul Q e o b d k)
    (ad : am_mul Q e o a d l) (bc : am_mul Q e o b c m)
    (hu : rc_count Q e o u) (ku : IntrinsicSum Q k u j) (lm : IntrinsicSum Q l m v)
    (uu : am_mul Q e o u u r) (vv : am_mul Q e o v v s) : IntrinsicSum Q r s n := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have hx := count_mul w ha ha aa
  have hy := count_mul w hb hb bb
  have hg := count_mul w hc hc cc
  have hh := count_mul w hd hd dd
  have hp := count_add w hx hy xy
  obtain ⟨a1,_,xg⟩ := cd_mul w hx hg
  obtain ⟨b1,_,yh⟩ := cd_mul w hy hh
  obtain ⟨c1,_,xh⟩ := cd_mul w hx hh
  obtain ⟨d1,_,yg⟩ := cd_mul w hy hg
  obtain ⟨p1,_,pg⟩ := cd_mul w hp hg
  obtain ⟨q1,_,ph⟩ := cd_mul w hp hh
  obtain ⟨a2,abSum⟩ := plus a1 b1
  obtain ⟨b2,dcSum⟩ := plus d1 c1
  have split := raq_medial w (ad_right w law xy xg yg pg)
    (an_swap w (ad_right w law xy xh yh ph)) abSum dcSum (ag_distrib w gh pg ph pq)
  obtain ⟨i,hi,ab⟩ := cd_mul w ha hb
  obtain ⟨z,hz,cd⟩ := cd_mul w hc hd
  obtain ⟨t,_,iz⟩ := cd_mul w hi hz
  have jk := aq_quad w ab cd ac bd iz
  have cross := aq_quad w ab (aq_comm w cd (cd_axis w hd)) ad bc iz
  obtain ⟨t1,tt⟩ := plus t t
  have hl := count_mul w ha hd ad
  have hm := count_mul w hb hc bc
  have hv := count_add w hl hm lm
  obtain ⟨l1,_,lv⟩ := cd_mul w hl hv
  obtain ⟨m1,_,mv⟩ := cd_mul w hm hv
  have cl := ag_distrib w lm (aq_quad w aa dd ad ad xh) cross lv
  have dm := ad_right w law lm cross (aq_quad w bb cc bc bc yg) (aq_comm w mv (cd_axis w hv))
  have sum := raq_medial w cl (an_swap w dm) (an_swap w dcSum) tt (ad_right w law lm lv mv vv)
  have hk := count_mul w hb hd bd
  obtain ⟨k1,_,uk⟩ := cd_mul w hu hk
  obtain ⟨j1,_,uj⟩ := cd_mul w hu (count_mul w ha hc ac)
  have bt := ad_right w law ku (aq_quad w bb dd bd bd yh) uk jk
  have ta := ad_right w law ku (aq_comm w jk (cd_axis w hk)) uj (aq_quad w aa cc ac ac xg)
  obtain ⟨r1,tr⟩ := plus t r
  have br := az_rotate w bt (ag_distrib w ku uk uu uj) tr
  have total := az_rotate w ta (an_swap w br) abSum
  exact az_rotate w (an_swap w (bezout_translate w tr tt total)) (an_swap w sum) split

#print axioms op_compose_legs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
