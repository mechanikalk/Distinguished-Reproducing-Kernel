import OPFreePeriod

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

/-- A divisor of a pure power that misses the base is a unit. -/
theorem op_pure_unit (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (pow : rpow_at Q e o r k a)
    (hb : rc_count Q e o b) (ba : CountDvd Q e o b a)
    (rb : ¬ CountDvd Q e o r b) : SameRow Q b e := by
  have one := count_one w
  have re : ¬ CountDvd Q e o r e := by
    rintro ⟨v,hv,rv⟩
    exact hr.2.2.1 (factor_one w hr.1 hv rv).1
  have ha := op_period_power_count w hr.1 pow
  obtain ⟨v,hv,bv⟩ := (op_base_hits w hr pow one re (am_one_right w (cd_axis w ha)) hb).mp ⟨ba,rb⟩
  exact (factor_one w hb hv bv).1

/-- A nonunit divisor either gives exactly the base or it
    contributes at least twice. -/
theorem op_pure_twice (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (pow : rpow_at Q e o r k a) (rr : am_mul Q e o r r p)
    (hb : rc_count Q e o b) (ba : CountDvd Q e o b a) (ne : ¬ SameRow Q b e) :
    SameRow Q b r ∨ CountDvd Q e o p b := by
  obtain ⟨v,hv,rv⟩ := (cd_decide w hr.1 hb).resolve_right
    (fun rb => ne (op_pure_unit w hr pow hb ba rb))
  rcases cd_decide w hr.1 hv with ⟨u,hu,ru⟩|miss
  · exact .inr ⟨u,hu,am_compose w rr ru rv⟩
  have va := cd_trans w (show CountDvd Q e o v b from
    ⟨r,hr.1,aq_comm w rv (cd_axis w hv)⟩) ba
  exact .inl (am_congr w rv (am_one_right w (cd_axis w hr.1)) am_refl
    (op_pure_unit w hr pow hv va miss))

#print axioms op_pure_unit
#print axioms op_pure_twice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
