import OPHalfCut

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

/-- After removing a full odd prime power from a perfect endpoint,
    the deficiency of the smaller count divides its double exactly
    when the removed exponent is one. -/
theorem op_gap_exponent (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k a)
    (base : DivisorRead Q e o m j u) (am : am_mul Q e o a m n)
    (read : DivisorRead Q e o n c s) (mm : IntrinsicSum Q m m z)
    (free : ¬ CountDvd Q e o p z) (perfect : IntrinsicSum Q n n s)
    (hg : rc_count Q e o g) (ug : IntrinsicSum Q u g z) :
    CountDvd Q e o g z ↔ SameRow Q k e := by
  have law := an_group w
  obtain ⟨v,h,x,gcd,av,_,uh,ph,xv⟩ :=
    (op_completion w hp pow base am read mm free).mp perfect
  have gh := law.cancel ug uh am_refl
  have pg := am_move w ph am_refl (am_rev gh) am_refl
  have nv : ¬ SameRow Q v o := fun vo =>
    (divisor_prefix_live w (count_read_counts w base.2).1 base.2 base.1).2
      ((am_zero w av).mpr (.inr vo))
  have one := rpow_one w (cd_axis w hp.1)
  constructor
  · intro gz
    have vg := cd_diff w gcd.1 hg gcd.2.2.1 gcd.2.1 ug
    have gv := cd_diff w hg gcd.1 ⟨p,hp.1,aq_comm w pg (cd_axis w hg)⟩ gz xv
    have same := cd_antisymm w vg gv
    have ux := law.cancel (an_swap w ug)
      (an_swap w ((ag_rows w am_refl same am_refl).mp xv)) am_refl
    have ap := (am_cancel w nv (aq_comm w av (cd_axis w gcd.1))
      (aq_comm w (am_move w pg am_refl (am_rev same) am_refl) (cd_axis w gcd.1))).mpr ux
    have tk := (multiplicity_power w hp (rpow_move w pow am_refl am_refl ap) p).1 am_refl
    exact tally_unique w (hit_weight w p) tk ((multiplicity_power w hp one p).1 am_refl)
  intro ke
  have ap := rpow_congr w pow one am_refl ke
  obtain ⟨i,b,power,_⟩ := divisor_read_exists w hp.1 hp.2.1
  have hu := (count_read_counts w base.2).2.2
  have pv := am_move w av ap am_refl am_refl
  have bv := op_ratio_test w hp one power hu gcd.1 pv hg ug pg xv
  have uv := ad_right w law (divisor_prime w hp power).2 pv am_one_left bv
  exact cd_move w gcd.2.1 (law.cancel uv ug am_refl) am_refl

#print axioms op_gap_exponent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
