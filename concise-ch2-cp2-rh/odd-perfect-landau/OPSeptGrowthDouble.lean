import OPSeptGapLimit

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

/-- At length L ≥ 25 the doubling comparison gives 4c < 2^k.
    Use 7 ≤ 10 for both factors of the square. -/
theorem op_sept_growth_double {F S L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (seven : IntrinsicSum Q t l S) (gg : am_mul Q e o F F g)
    (pow : rpow_at Q e o d k a) (ke : IntrinsicSum Q k e L)
    (big : Within Q e o g L) (hc : rc_count Q e o c) (bound : Within Q e o c n)
    (sl : am_mul Q e o S L m) (square : am_mul Q e o m m n)
    (lc : am_mul Q e o l c x) : Smaller Q e o x a := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have hF := rc_succ hl five
  have hL := rc_succ (rpow_count pow) ke
  obtain ⟨r,hr,dr⟩ := cd_mul w hd hF
  obtain ⟨u,hu,ru⟩ := cd_mul w hr hL
  obtain ⟨v,hv,uv⟩ := cd_mul w hu hu
  obtain ⟨b,_,rb⟩ := cd_mul w hr hv
  have ba := op_growth_five_double w two three four five gg dr ke pow ru uv rb big
  have lf : Within Q e o l F := ⟨e,one,five⟩
  have tf : Within Q e o t F := ⟨d,hd,az_rotate w four two five⟩
  have sr := op_limit_add w tf lf seven ((ri_double w two).mp dr)
  have lr := within_trans w (show Within Q e o l S from ⟨t,ht,an_swap w seven⟩) sr
  have mu := op_within_mul w hL sr (aq_comm w sl (cd_axis w hL)) (aq_comm w ru (cd_axis w hL))
  have hm := count_mul w (count_add w ht hl seven) hL sl
  have cv := within_trans w bound (op_mul_limits w hu hm mu mu square uv)
  exact op_limit_strict w (count_mul w hl hc lc) (op_period_power_count w hd pow)
    (op_mul_limits w hr hc lr cv lc rb) ba

/-- At length at least 25 the exponent has a predecessor. -/
theorem op_sept_growth_predecessor {F L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (gg : am_mul Q e o F F g) (hk : rc_count Q e o k)
    (ke : IntrinsicSum Q k e L) (big : Within Q e o g L) :
    ∃ i, rc_count Q e o i ∧ IntrinsicSum Q i e k := by
  have ht := rc_succ (rc_succ (count_one w) two) three
  have hl := rc_succ ht four
  have hF := rc_succ hl five
  have nF := roc_live w hl five
  have fg := divisor_within w hF (aq_live w gg nF nF)
    (show CountDvd Q e o F g from ⟨F,hF,gg⟩)
  refine (rc_cases hk).resolve_left fun ko => ?_
  have el := (rc_add_zero w ko).mp (an_swap w ke)
  have le : Within Q e o L e := ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev el)⟩
  exact read_no_back w (show Smaller Q e o e F from ⟨l,hl,roc_live w ht four,an_swap w five⟩)
    (within_trans w fg (within_trans w big le))

#print axioms op_sept_growth_double
#print axioms op_sept_growth_predecessor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
