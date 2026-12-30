import OPFifthMinusIdentity

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

/-- For x+r = 2x² and x at least five, the term 3x²+4 is
    strictly above 4x and at most 4x+2r. The upper comparison
    uses 2r+2x = 4x² and 4 ≤ 2x. -/
theorem op_fifth_minus_bounds {F A W K : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (hx : rc_count Q e o x) (fx : Within Q e o F x)
    (xx : am_mul Q e o x x a) (da : am_mul Q e o d a A)
    (hr : rc_count Q e o r) (xr : IntrinsicSum Q x r A)
    (ta : am_mul Q e o t a h) (hk : IntrinsicSum Q h l K)
    (lx : am_mul Q e o l x W) :
    Smaller Q e o W K ∧ ∃ q v, IntrinsicSum Q r r q ∧
      IntrinsicSum Q W q v ∧ Within Q e o K v := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have dd := op_four w two three four
  have ha := count_mul w hx hx xx
  have hh := count_mul w ht ha ta
  have low := within_trans w (show Within Q e o l F from ⟨e,one,five⟩) fx
  have wa := op_within_mul w hx low (aq_comm w lx (cd_axis w hx)) xx
  have ah := op_within_mul w ha (show Within Q e o e t from ⟨d,hd,an_swap w three⟩)
    (am_one_right w (cd_axis w ha)) (aq_comm w ta (cd_axis w ha))
  refine ⟨op_limit_strict w (count_mul w hl hx lx) (count_add w hh hl hk)
    (within_trans w wa ah) ⟨l,hl,roc_live w ht four,hk⟩,?_⟩
  obtain ⟨m,_,dx⟩ := cd_mul w hd hx
  obtain ⟨q,_,dr⟩ := cd_mul w hd hr
  obtain ⟨p,_,la⟩ := cd_mul w hl ha
  obtain ⟨v,pv⟩ := (an_group w).reversible.toProbeSum.total p m
  have mq := ag_distrib w xr dx dr (op_reassociate w dd da la)
  have mm := (ri_double w two).mp (op_reassociate w dd dx lx)
  have qw := az_rotate w (an_swap w mq) mm pv
  have dl : Within Q e o d l := ⟨d,hd,(ri_double w two).mp dd⟩
  have lm := op_within_mul w hd (within_trans w dl low) dd dx
  have hp : Within Q e o h p := ⟨a,ha,ad_right w (an_group w) four ta am_one_left la⟩
  exact ⟨q,v,(ri_double w two).mp dr,an_swap w qw,op_limit_add w hp lm hk pv⟩

/-- A square H cannot satisfy r²+K = W+H in this range.
    The next square adds a further unit after the two copies of r. -/
theorem op_fifth_minus_between {R W K H : X} (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (rr : am_mul Q e o r r R)
    (hy : rc_count Q e o y) (yy : am_mul Q e o y y H)
    (rk : IntrinsicSum Q R K u) (wh : IntrinsicSum Q W H u)
    (wk : Smaller Q e o W K) (rq : IntrinsicSum Q r r q)
    (wq : IntrinsicSum Q W q v) (kv : Within Q e o K v) : False := by
  have plus := (an_group w).reversible.toProbeSum.total
  rcases op_bound w hy hr with yr|ry
  · obtain ⟨a,ra⟩ := plus R W
    have ua := (op_shift w wh (an_swap w ra)).mpr (op_double_band_square w hy hr yr yy rr)
    exact read_no_back w wk ((op_shift w rk ra).mp ua)
  obtain ⟨i,re⟩ := plus r e
  obtain ⟨s,ir⟩ := plus i r
  have hi := rc_succ hr re
  obtain ⟨a,_,ii⟩ := cd_mul w hi hi
  have rs := op_gap_difference w hr (count_one w) hi re ir rr am_one_left ii
  have ah := op_double_band_square w hi hy (op_many_succ w ry re) ii yy
  obtain ⟨b,aw⟩ := plus a W
  obtain ⟨g,sw⟩ := plus s W
  have bu := (op_shift w (an_swap w aw) wh).mpr ah
  have gk := (op_shift w (az_rotate w rs sw aw) rk).mp bu
  have sq := (op_shift w (an_swap w sw) wq).mp (within_trans w gk kv)
  exact read_no_back w ⟨e,count_one w,am_one_live w,bezout_translate w re rq (an_swap w ir)⟩ sq

#print axioms op_fifth_minus_bounds
#print axioms op_fifth_minus_between
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
