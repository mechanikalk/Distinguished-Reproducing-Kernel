import OPFiveLength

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

/-- Four copies of six are the predecessor of the square of five.
    Thus (4³)⁴ is the power of two at this predecessor. -/
theorem op_growth_five_power (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e g)
    (gg : am_mul Q e o g g v) (ke : IntrinsicSum Q k e v)
    (ll : am_mul Q e o l l a) (la : am_mul Q e o l a b)
    (bb : am_mul Q e o b b c) (cc : am_mul Q e o c c s) : rpow_at Q e o d k s := by
  have law := an_group w
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have hg := rc_succ hl five
  obtain ⟨i,ge⟩ := law.reversible.toProbeSum.total g e
  have dt : am_mul Q e o d t i :=
    (ri_double w two).mpr (az_rotate w (az_rotate w four two five) three ge)
  obtain ⟨m,_,lg⟩ := cd_mul w hl hg
  have mg := ad_right w law five lg am_one_left gg
  obtain ⟨j,_,li⟩ := cd_mul w hl (rc_succ hg ge)
  have ml := ag_distrib w ge lg (am_one_right w (cd_axis w hl)) li
  have jk := rc_injective w (bezout_translate w five ml mg) ke am_refl
  have il := am_move w (aq_comm w li (cd_axis w (rc_succ hg ge))) am_refl am_refl jk
  have d2 := rpow_succ (rpow_one w (cd_axis w hd)) two (op_four w two three four)
  have l3 := rpow_succ (rpow_succ (rpow_one w (cd_axis w hl)) two ll) three la
  have hb := count_mul w hl (count_mul w hl hl ll) la
  have b2 := rpow_succ (rpow_one w (cd_axis w hb)) two bb
  have b4 := rpow_add w b2 b2 ((ri_double w two).mp (op_four w two three four)) cc
  exact op_iterated_power w (op_iterated_power w d2 l3 dt) b4 il

/-- Multiplication respects the two separate count comparisons. -/
theorem op_mul_limits (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b) (hx : rc_count Q e o x)
    (ab : Within Q e o a b) (xy : Within Q e o x y)
    (ax : am_mul Q e o a x u) (by' : am_mul Q e o b y v) : Within Q e o u v := by
  obtain ⟨c,_,bx⟩ := cd_mul w hb hx
  exact op_target_bound w hx ab ax bx (op_within_mul w hb xy bx by')

#print axioms op_growth_five_power
#print axioms op_mul_limits
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
