import OPFiveThirty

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

/-- Modulo eleven, five agrees with four squared. The return
    of four at ten gives a return of five at five. Since eleven
    misses four, it divides the length-five reading. -/
theorem op_five_eleven_read {F S I : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (seven : IntrinsicSum Q t l S) (eleven : IntrinsicSum Q S l I)
    (fourth : rpow_at Q e o F l g) (scan : DivisorRead Q e o g h q) :
    CountPrime Q e o I ∧ CountDvd Q e o I q ∧ CongruentCount Q e o F I e := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have nl := roc_live w ht four
  have hf := op_five_prime w two three four five
  have hs := op_seven_prime w two three four seven
  obtain ⟨x,_,tl⟩ := cd_mul w ht hl
  obtain ⟨hi,ie⟩ := op_class_eleven_prime w two three four five seven eleven tl
  have miss := fixed_small_nonmultiple w hi.1 hi.2.1 hl nl ⟨S,hs.1,hs.2.1,an_swap w eleven⟩
  obtain ⟨j,_,df⟩ := cd_mul w hd hf.1
  have ten := raq_medial w (az_rotate w four two five) five seven three ((ri_double w two).mp df)
  have ji := bezout_translate w four ten eleven
  obtain ⟨z,_,ll⟩ := cd_mul w hl hl
  have xz := ad_right w (an_group w) four tl am_one_left ll
  have iz := az_rotate w ie (an_swap w five) xz
  have fz := residue_add_multiple w hf.1 hi.1 hi.2.1 one
    (am_one_right w (cd_axis w hi.1)) (an_swap w iz)
  obtain ⟨a,b,fa,zb,ab⟩ := op_correction_powers w hi.1 hi.2.1 fz hf.1
  have lb := op_iterated_power w (rpow_succ (rpow_one w (cd_axis w hl)) two ll) zb df
  have ae := residue_trans w hi.1 ab (op_prime_return w hi ji hl miss lb)
  have iq := ((op_power_hit w hf hi fourth scan ((rpow_step w fourth five).mp fa) five).1.mp ae).resolve_left
    (fun fe => miss (residue_gap_dvd w hi.1 hl (an_swap w five) (residue_symm fe)))
  have fe := residue_symm (residue_add_multiple w one hl nl one
    (am_one_right w (cd_axis w hl)) (an_swap w five))
  have fi := op_class_eleven_distinct w two three four seven eleven hf fe
  exact ⟨hi,iq,op_period_five_class w two three four five hi hf fourth scan iq (fun eq => fi (am_rev eq))⟩

#print axioms op_five_eleven_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
