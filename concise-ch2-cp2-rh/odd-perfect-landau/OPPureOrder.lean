import OPPureLength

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

/-- The complete power returns at the length h. A second
    return at a length missing h would give y and then q
    congruent to one. -/
theorem op_pure_order (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r) (rd : ¬ CountDvd Q e o r d)
    (pow : rpow_at Q e o r k a) (hq : CountPrime Q e o q)
    (full : rpow_at Q e o q j y) (power : DivisorRead Q e o y c b)
    (nj : ¬ SameRow Q j o) (ba : CountDvd Q e o b a)
    (je : IntrinsicSum Q j e h) :
    CountPrime Q e o h ∧ (∃ z, rpow_at Q e o y h z ∧ CongruentCount Q e o r z e) ∧
      ¬ OPFreePeriod Q e o h r y := by
  have hh := op_pure_length w two hr rd pow hq full power nj ba je
  have hy := (count_read_counts w power.2).1
  have rb := op_donor_power_hit w hr pow hq full power nj ba
  obtain ⟨u,_,qy⟩ := cd_mul w hq.1 hy
  have ue := (op_power_hit w hq hr full power qy je).1.mpr (.inr rb)
  obtain ⟨z,yh,ze⟩ := op_period_swap w hr.1 hr.2.1 full (rpow_succ full je qy) ue
  refine ⟨hh,⟨z,yh,ze⟩,?_⟩
  rintro ⟨l,v,miss,yl,ve⟩
  have cop := op_image_coprime w hh.1 ((count_image_prime w hh.1 hh.2.1).mp hh) miss
  have ye := op_period_consecutive w hr hy yl yh ve ze cop
  have uq := residue_mul_right w hr.1 hr.2.1 ye hq.1 (aq_comm w qy (cd_axis w hy)) am_one_left
  exact op_pure_base w two hr rd pow hq full power nj ba
    (residue_trans w hr.1 (residue_symm uq) ue)

/-- If the whole product returns to one, a period of the
    complement is also a period of the removed factor. -/
theorem op_length_complement (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (hy : rc_count Q e o y)
    (ym : am_mul Q e o y m x) (xe : CongruentCount Q e o r x e)
    (back : OPFreePeriod Q e o h r m) : OPFreePeriod Q e o h r y := by
  obtain ⟨k,b,hk,mk,be⟩ := back
  obtain ⟨a,_,yk,_⟩ := rpow_total w (cd_axis w hy) (rpow_count mk)
  have ha := op_period_power_count w hy yk
  obtain ⟨c,ab,_⟩ := am_total w (cd_axis w ha) b
  have ce := op_period_raise w hr.1 hr.2.1 xe ((rpow_product w ym yk mk).mpr ab)
  have ca := residue_mul w hr.1 hr.2.1 (residue_refl w ha hr.1 hr.2.1) be ab
    (am_one_right w (cd_axis w ha))
  exact ⟨k,a,hk,yk,residue_trans w hr.1 (residue_symm ca) ce⟩

#print axioms op_pure_order
#print axioms op_length_complement
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
