import OPStairResidual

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

/-- A multiplier of six would leave 3σ(a) as the complement.
    Its full power supplying three leaves the excluded square. -/
theorem op_stair_six {F S : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (six : IntrinsicSum Q t t S)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (pa : CountDvd Q e o p a)
    (base : DivisorRead Q e o m j u) (am : am_mul Q e o a m n)
    (free : ¬ CountDvd Q e o p m) (sa : am_mul Q e o S a u) : False := by
  have hm := (count_read_counts w base.2).1
  obtain ⟨ha,na⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  have oa : ¬ CountDvd Q e o d a := fun da => odd (cd_trans w da ⟨m,hm,am⟩)
  have om : ¬ CountDvd Q e o d m := fun dm =>
    odd (cd_trans w dm ⟨a,ha,aq_comm w am (cd_axis w hm)⟩)
  have op' : ¬ CountDvd Q e o d p := fun dp => oa (cd_trans w dp pa)
  obtain ⟨h,b,first,_,hb,_⟩ := divisor_read_exists w ha na
  have bu := (op_chain_product w hp pow free am first base read).2
  have ht := count_prime_three w two three
  obtain ⟨x,_,bt⟩ := cd_mul w hb ht.1
  obtain ⟨z,_,bs⟩ := cd_mul w hb (count_add w ht.1 ht.1 six)
  have za := am_compose w bs sa bu
  obtain ⟨v,_,xa⟩ := cd_mul w (count_mul w hb ht.1 bt) ha
  have xx := ag_distrib w six bt bt bs
  have vn := ri_half_unique w (ad_right w (an_group w) xx xa xa za) perfect am_refl
  have xm := (am_cancel w na (aq_comm w xa (cd_axis w ha)) am).mpr vn
  have tb := am_move w (aq_comm w bt (cd_axis w ht.1)) am_refl am_refl xm
  obtain ⟨r,y,c',v',fr,hy,yy,scan,va⟩ :=
    op_hex_split w two three four five six hp op' pow oa first base om free tb sa
  exact op_stair_residual w two three four five hp op' pow first om tb fr hy yy scan va

/-- The multiplier of a nonunit full power reaches seven. -/
theorem op_stair_multiplier {F S T : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (six : IntrinsicSum Q t t S) (seven : IntrinsicSum Q S e T)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (pa : CountDvd Q e o p a)
    (base : DivisorRead Q e o m j u) (am : am_mul Q e o a m n)
    (free : ¬ CountDvd Q e o p m) (hv : rc_count Q e o v) (av : am_mul Q e o a v u) :
    Within Q e o T v := by
  obtain ⟨i,hi,ni,fi⟩ := op_multiplier_six w two three four five read odd perfect hp pow base am free hv av
  obtain ⟨q,hq,qe⟩ := (rc_cases hi).resolve_left ni
  obtain ⟨b,fe⟩ := (an_group w).reversible.toProbeSum.total F e
  have bs := (an_group w).single (az_rotate w (az_rotate w four two five) three fe) six
  have fs := (ag_rows w am_refl am_refl bs).mp fe
  have sq := an_swap w (az_rotate w qe (an_swap w fs) (an_swap w fi))
  have nq : ¬ SameRow Q q o := by
    intro qo
    have sv := (rc_add_zero w qo).mp sq
    have sa := am_move w (aq_comm w av (cd_axis w hv)) (am_rev sv) am_refl am_refl
    exact op_stair_six w two three four five six read odd perfect hp pow pa base am free sa
  obtain ⟨r,hr,re⟩ := (rc_cases hq).resolve_left nq
  exact ⟨r,hr,an_swap w (az_rotate w re (an_swap w seven) (an_swap w sq))⟩

#print axioms op_stair_six
#print axioms op_stair_multiplier
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
