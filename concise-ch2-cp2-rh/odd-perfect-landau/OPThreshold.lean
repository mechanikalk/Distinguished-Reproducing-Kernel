import OPDeficit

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

/-- Take lower bounds 3, m+1 and a+1 for the three primes.
    If m=3+h and 4m=ha with h positive, the three passes
    leave a proper divisor. Its quotient supplies another prime. -/
theorem op_threshold (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (read : DivisorRead Q e o n c s) (perfect : IntrinsicSum Q n n s)
    (hp : CountPrime Q e o p) (hq : CountPrime Q e o q) (hr : CountPrime Q e o r)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o) (ha : rc_count Q e o a)
    (th : IntrinsicSum Q t h m) (me : IntrinsicSum Q m e x) (ae : IntrinsicSum Q a e i)
    (lm : am_mul Q e o l m j) (ha' : am_mul Q e o h a j)
    (tp : Within Q e o t p) (xq : Within Q e o x q) (ir : Within Q e o i r) :
    ∃ z, CountPrime Q e o z ∧ CountDvd Q e o z n ∧
      (¬ SameRow Q z p) ∧ (¬ SameRow Q z q) ∧ ¬ SameRow Q z r := by
  obtain ⟨u,a',v,b,y,g,i',j',k,hu,ha'',hv,hb,hy,hg,ua,vb,yg,pu,qv,ry,b1,b2,b3,last⟩ :=
    op_three_passes w read hp hq hr
  have hn := (count_read_counts w read.2).1
  have ht := rc_succ (rc_succ (count_one w) two) three
  have hm := count_add w ht hh th
  obtain ⟨z,hz,tx⟩ := cd_mul w ht (rc_succ hm me)
  obtain ⟨r',_,jn⟩ := cd_mul w (count_mul w hh ha ha') hn
  obtain ⟨s',_,zb⟩ := cd_mul w hz hb
  have rs := op_two_bounds w hn hu ha'' hv hb hm two three four me tp xq perfect
    ua vb pu qv b1 b2 lm tx jn zb
  obtain ⟨u',_,tm⟩ := cd_mul w ht hm
  have ut := ag_distrib w me tm (am_one_right w (cd_axis w ht)) tx
  have um := ad_right w (an_group w) four tm am_one_left lm
  have zh := bezout_translate w th ut um
  exact last (op_deficit w hn read.1 hy hg hh nh ha hz zh ha' ae ir jn zb rs yg ry b3)

/-- The two thresholds come from m=4, h=1, a=16 and
    m=6, h=3, a=8. Construct them using the same doubled rows. -/
theorem op_thresholds (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e m) (seven : IntrinsicSum Q t l v)
    (ll : IntrinsicSum Q l l a) (la : IntrinsicSum Q l a b) (bl : IntrinsicSum Q b l g)
    (ge : IntrinsicSum Q g e i) (ae : IntrinsicSum Q a e j)
    (read : DivisorRead Q e o n c s) (perfect : IntrinsicSum Q n n s)
    (hp : CountPrime Q e o p) (hq : CountPrime Q e o q) (hr : CountPrime Q e o r)
    (tp : Within Q e o t p)
    (bounds : (Within Q e o m q ∧ Within Q e o i r) ∨ (Within Q e o v q ∧ Within Q e o j r)) :
    ∃ z, CountPrime Q e o z ∧ CountDvd Q e o z n ∧
      (¬ SameRow Q z p) ∧ (¬ SameRow Q z q) ∧ ¬ SameRow Q z r := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have ha := count_add w hl hl ll
  obtain ⟨z,_,ld⟩ := cd_mul w hl hd
  have za := (an_group w).single (ag_distrib w two (am_one_right w (cd_axis w hl))
    (am_one_right w (cd_axis w hl)) ld) ll
  have dl := aq_comm w (am_move w ld am_refl am_refl za) (cd_axis w hd)
  rcases bounds with ⟨mq,ir⟩|⟨vq,jr⟩
  · obtain ⟨u,_,lu⟩ := cd_mul w hl hl
    have aa := ad_right w (an_group w) (az_rotate w three two four) dl dl lu
    have ag := az_rotate w (an_swap w la) ll bl
    have lg := am_move w lu am_refl am_refl ((an_group w).single aa ag)
    exact op_threshold w two three four read perfect hp hq hr (count_one w)
      (am_one_live w) (count_add w ha ha ag) four five ge lg am_one_left tp mq ir
  obtain ⟨u,tu⟩ := (an_group w).reversible.toProbeSum.total t t
  have uv := bezout_translate w four tu seven
  obtain ⟨r',_,lt⟩ := cd_mul w hl ht
  obtain ⟨s',_,lu⟩ := cd_mul w hl (count_add w ht ht tu)
  obtain ⟨b',_,ta⟩ := cd_mul w ht ha
  have rs := ag_distrib w tu lt lt lu
  have tl := aq_comm w lt (cd_axis w ht)
  have ts := am_move w ta am_refl am_refl ((an_group w).single (ag_distrib w ll tl tl ta) rs)
  exact op_threshold w two three four read perfect hp hq hr ht (roc_live w hd three)
    ha tu uv ae lu ts tp vq jr

#print axioms op_threshold
#print axioms op_thresholds
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
