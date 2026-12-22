import OPOctBound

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

/-- If the complement reads eighteen times the power, the whole
    reading forces that same complement to equal nine times the
    reading of the power. The two equations are incompatible. -/
theorem op_oct_miss {F N E : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (tt : am_mul Q e o t t N) (de : am_mul Q e o d N E)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (pa : CountDvd Q e o p a)
    (base : DivisorRead Q e o m j u) (am : am_mul Q e o a m n)
    (free : ¬ CountDvd Q e o p m) (ea : am_mul Q e o E a u) : False := by
  have hm := (count_read_counts w base.2).1
  obtain ⟨ha,na⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  have oa : ¬ CountDvd Q e o d a := fun da => odd (cd_trans w da ⟨m,hm,am⟩)
  have om : ¬ CountDvd Q e o d m := fun dm =>
    odd (cd_trans w dm ⟨a,ha,aq_comm w am (cd_axis w hm)⟩)
  have op' : ¬ CountDvd Q e o d p := fun dp => oa (cd_trans w dp pa)
  obtain ⟨h,b,first,_,hb,_⟩ := divisor_read_exists w ha na
  have bu := (op_chain_product w hp pow free am first base read).2
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hN := count_mul w ht ht tt
  obtain ⟨x,hx,bn⟩ := cd_mul w hb hN
  obtain ⟨z,_,be⟩ := cd_mul w hb (count_mul w hd hN de)
  have za := am_compose w be ea bu
  obtain ⟨v,_,xa⟩ := cd_mul w hx ha
  have xx := ag_distrib w ((ri_double w two).mp de) bn bn be
  have vn := ri_half_unique w (ad_right w (an_group w) xx xa xa za) perfect am_refl
  have xm := (am_cancel w na (aq_comm w xa (cd_axis w ha)) am).mpr vn
  have nb := am_move w (aq_comm w bn (cd_axis w hN)) am_refl am_refl xm
  exact op_oct_bound w two three four five tt de hp op' pow oa first base om free nb ea

#print axioms op_oct_miss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
