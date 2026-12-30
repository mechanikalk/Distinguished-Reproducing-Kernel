import OPSpanOrder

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

/-- At J = 5, the earlier comparison 25 + 2 = 27 gives
    25 ≤ 3p. Squaring and using 9 < 12 ≤ p gives 5⁴ < p³. -/
theorem op_span_growth_base {F T : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (twelve : am_mul Q e o t l T) (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (tp : Within Q e o T p) (pow : rpow_at Q e o p t a)
    (ff : am_mul Q e o F F x) (sq : am_mul Q e o x x y) : Smaller Q e o y a := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hf := rc_succ (rc_succ ht four) five
  have hx := count_mul w hf hf ff
  obtain ⟨n,hn,tt⟩ := cd_mul w ht ht
  obtain ⟨v,_,tn⟩ := cd_mul w ht hn
  have xv := op_nona_twenty_seven w two three four five ff tt tn
  have nt := ag_distrib w four tt (am_one_right w (cd_axis w ht)) twelve
  have low := within_trans w (show Within Q e o n T from ⟨t,ht,nt⟩) tp
  have gap := (op_bound w hp hn).resolve_left fun pn =>
    read_no_back w (show Smaller Q e o n T from ⟨t,ht,roc_live w hd three,nt⟩) (within_trans w tp pn)
  obtain ⟨b,hb,tb⟩ := cd_mul w ht hp
  have xb := within_trans w (show Within Q e o x v from ⟨d,hd,xv⟩) (op_within_mul w ht low tn tb)
  obtain ⟨r,hr,pp⟩ := cd_mul w hp hp
  obtain ⟨u,_,nr⟩ := cd_mul w hn hr
  have pr := (rpow_step w (rpow_succ (rpow_one w (cd_axis w hp)) two pp) three).mp pow
  have yu := op_mul_limits w hb hx xb xb sq (aq_quad w tt pp tb tb nr)
  have ua := op_growth_three_scale w hr (aq_live w pp np np) gap
    (aq_comm w nr (cd_axis w hr)) (aq_comm w pr (cd_axis w hr))
  exact op_limit_strict w (count_mul w hx hx sq) (op_period_power_count w hp pow) yu ua

/-- The next square is at most twice the preceding one.
    Squaring this bound costs four copies, covered by p. -/
theorem op_span_growth_step (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (lp : Within Q e o l p)
    (hi : rc_count Q e o i) (ti : Within Q e o t i) (ij : IntrinsicSum Q i e j)
    (ii : am_mul Q e o i i r) (rr : am_mul Q e o r r s)
    (jj : am_mul Q e o j j x) (sq : am_mul Q e o x x y)
    (hu : rc_count Q e o u) (pu : am_mul Q e o p u v)
    (su : Smaller Q e o s u) : Smaller Q e o y v := by
  have hd := rc_succ (count_one w) two
  have hl := rc_succ (rc_succ hd three) four
  have hj := rc_succ hi ij
  have hr := count_mul w hi hi ii
  have hs := count_mul w hr hr rr
  have hx := count_mul w hj hj jj
  obtain ⟨a,ha,dr⟩ := cd_mul w hd hr
  obtain ⟨b,_,ls⟩ := cd_mul w hl hs
  obtain ⟨c,_,ps⟩ := cd_mul w hp hs
  have xa := op_double_growth_square w two three hi ti ij ii dr jj
  have aa := aq_quad w (op_four w two three four) rr dr dr ls
  have yb := op_mul_limits w ha hx xa xa sq aa
  have bc := op_within_mul w hs lp (aq_comm w ls (cd_axis w hs)) (aq_comm w ps (cd_axis w hs))
  exact op_limit_strict w (count_mul w hx hx sq) (count_mul w hp hu pu) (within_trans w yb bc)
    (op_growth_three_scale w hp np su ps pu)

#print axioms op_span_growth_base
#print axioms op_span_growth_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
