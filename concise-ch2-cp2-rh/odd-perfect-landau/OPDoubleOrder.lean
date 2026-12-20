import OPNegate

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- When the square of p represents minus one, any exponent returning
    p to one is divisible by four. Squaring the return gives the first
    pair. Reading the original return at half the exponent gives the second. -/
theorem op_double_order (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hq : CountPrime Q e o q) (odd : ¬ CountDvd Q e o d q) (hp : CountPrime Q e o p)
    (pp : am_mul Q e o p p x) (xe : IntrinsicSum Q x e a) (qa : CountDvd Q e o q a)
    (pow : rpow_at Q e o p k b) (be : CongruentCount Q e o q b e)
    (dd : am_mul Q e o d d l) : CountDvd Q e o l k := by
  have hx := count_mul w hp.1 hp.1 pp
  obtain ⟨s,bb,_⟩ := am_total w (rpow_axis w pow) b
  have xk := (rpow_product w pp pow pow).mpr bb
  have se := residue_mul w hq.1 hq.2.1 be be bb am_one_left
  obtain ⟨v,hv,dv⟩ := op_negate_power w two hq odd hx xe qa xk se
  have vv := ad_right w (an_group w) two am_one_left am_one_left dv
  obtain ⟨t,_,pt,_⟩ := rpow_total w (cd_axis w hp.1) hv
  have xv := (rpow_product w pp pt pt).mpr ((rpow_add_iff w pt pt vv).mp pow)
  obtain ⟨u,hu,du⟩ := op_negate_power w two hq odd hx xe qa xv be
  exact ⟨u,hu,am_compose w dd du dv⟩

#print axioms op_double_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
