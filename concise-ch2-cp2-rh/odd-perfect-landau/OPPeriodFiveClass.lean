import OPPeriodFiveReturn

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

/-- If two exponents return q to one and are coprime, the
    counting Bézout identity supplies consecutive returns. -/
theorem op_period_consecutive (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hq : rc_count Q e o q)
    (qm : rpow_at Q e o q m x) (qn : rpow_at Q e o q n y)
    (xe : CongruentCount Q e o p x e) (ye : CongruentCount Q e o p y e)
    (cop : CountCoprime Q e o m n) : CongruentCount Q e o p q e := by
  have hm := rpow_count qm
  have hn := rpow_count qn
  obtain ⟨a,b,s,t,ha,hb,ma,nb,gap⟩ := (count_coprime_bezout w hm hn).mp cop
  obtain ⟨u,_,qu,_⟩ := rpow_total w (cd_axis w hq) (count_mul w hm ha ma)
  obtain ⟨v,_,qv,_⟩ := rpow_total w (cd_axis w hq) (count_mul w hn hb nb)
  have ue := op_multiple_return w hq hp.1 hp.2.1 qm qu ⟨a,ha,ma⟩ xe
  have ve := op_multiple_return w hq hp.1 hp.2.1 qn qv ⟨b,hb,nb⟩ ye
  rcases gap with st|ts
  · have uv := (rpow_step w qu st).mp qv
    have vq := residue_mul_right w hp.1 hp.2.1 ue hq (aq_comm w uv (rpow_axis w qu)) am_one_left
    exact residue_trans w hp.1 (residue_symm vq) ve
  have vu := (rpow_step w qv ts).mp qu
  have uq := residue_mul_right w hp.1 hp.2.1 ve hq (aq_comm w vu (rpow_axis w qv)) am_one_left
  exact residue_trans w hp.1 (residue_symm uq) ue

/-- A hit on a chain of prime length m forces p to equal m or
    to have predecessor divisible by m. In the other case, q
    would return at adjacent exponents and the hit would divide m. -/
theorem op_period_prime_class (w : rw_marked Q e o f M D P)
    (hm : CountPrime Q e o m) (hp : CountPrime Q e o p) (hq : CountPrime Q e o q)
    (pow : rpow_at Q e o q l n) (read : DivisorRead Q e o n i x)
    (le : IntrinsicSum Q l e m) (px : CountDvd Q e o p x)
    (diff : ¬ SameRow Q p m) : CongruentCount Q e o m p e := by
  have hn := (count_read_counts w read.2).1
  obtain ⟨z,_,qn⟩ := cd_mul w hq.1 hn
  have hit := op_power_hit w hq hp pow read qn le
  have ze := hit.1.mpr (.inr px)
  have pq : ¬ CountDvd Q e o p q := by
    intro div
    have pz := cd_trans w div (show CountDvd Q e o q z from ⟨n,hn,qn⟩)
    obtain ⟨b,hb,pb⟩ := residue_dvd_transport w hp.1 ze pz
    exact hp.2.2.1 (factor_one w hp.1 hb pb).1
  obtain ⟨k,hk,ke⟩ := (rc_cases hp.1).resolve_left hp.2.1
  obtain ⟨y,_,qy,_⟩ := rpow_total w (cd_axis w hq.1) hk
  have ye := op_prime_return w hp ke hq.1 pq qy
  rcases cd_decide w hm.1 hk with ⟨u,hu,mu⟩|miss
  · exact residue_symm (residue_add_multiple w (count_one w) hm.1 hm.2.1 hu mu (an_swap w ke))
  have cop : CountCoprime Q e o m k := by
    rintro r hr ⟨b,hb,rb⟩ rk
    rcases hm.2.2.2 r b hr hb rb with re|be
    · exact re
    have mr := am_congr w rb (am_one_right w (cd_axis w hr)) am_refl be
    exact (miss (cd_move w rk (am_rev mr) am_refl)).elim
  have qe := op_period_consecutive w hp hq.1 (rpow_succ pow le qn) qy ze ye cop
  obtain ⟨v,hv,pv⟩ := (hit.2 qe).mp px
  have ve := (hm.2.2.2 p v hp.1 hv pv).resolve_left hp.2.2.1
  exact (diff (am_rev (am_congr w pv (am_one_right w (cd_axis w hp.1)) am_refl ve))).elim

/-- Every prime other than five in the fourth-power reading
    is in the unit class modulo five. -/
theorem op_period_five_class (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e m)
    (hp : CountPrime Q e o p) (hq : CountPrime Q e o q)
    (fourth : rpow_at Q e o q l n) (read : DivisorRead Q e o n i x)
    (px : CountDvd Q e o p x) (diff : ¬ SameRow Q p m) :
    CongruentCount Q e o m p e :=
  op_period_prime_class w (op_five_prime w two three four five) hp hq fourth read five px diff

#print axioms op_period_consecutive
#print axioms op_period_prime_class
#print axioms op_period_five_class
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
