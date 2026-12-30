import OPLengthRepeat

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

/-- The reading b returns to one modulo the predecessor of r.
    Thus qy and q agree there. For a positive exponent the preceding
    power takes this comparison to y squared and y. -/
theorem op_idempotent_power (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (pow : rpow_at Q e o r k a)
    (hl : rc_count Q e o l) (le : IntrinsicSum Q l e r)
    (hq : CountPrime Q e o q) (full : rpow_at Q e o q j y)
    (power : DivisorRead Q e o y c b) (ba : CountDvd Q e o b a)
    (yy : am_mul Q e o y y z) : CongruentCount Q e o l z y := by
  have nl : ¬ SameRow Q l o := fun lo =>
    hr.2.2.1 (am_rev ((rc_add_zero w lo).mp (an_swap w le)))
  obtain ⟨hy,_,hb⟩ := count_read_counts w power.2
  rcases rc_cases (rpow_count full) with jo|⟨i,hi,ie⟩
  · have ye := rpow_congr w full (rpow_zero (cd_axis w hq.1)) am_refl jo
    exact residue_of_row w hl nl (count_mul w hy hy yy) (am_congr w yy am_one_left ye am_refl)
  have one := count_one w
  have re := residue_symm (residue_add_multiple w one hl nl one
    (am_one_right w (cd_axis w hl)) (an_swap w le))
  obtain ⟨n,rn⟩ := op_local_factor w hr pow hb ba
  have be := op_period_raise w hl nl re rn
  obtain ⟨m,hm,me⟩ := (rc_cases hq.1).resolve_left hq.2.1
  obtain ⟨t,_,qy⟩ := cd_mul w hq.1 hy
  obtain ⟨u,_,mb⟩ := cd_mul w hm hb
  have um := residue_mul_right w hl nl be hm (aq_comm w mb (cd_axis w hb)) am_one_left
  have tq := residue_add_right w hl nl um one (op_geometric w hq full power me qy mb) me
  obtain ⟨x,_,qi,_⟩ := rpow_total w (cd_axis w hq.1) hi
  have hx := op_period_power_count w hq.1 qi
  have xq := aq_comm w ((rpow_step w qi ie).mp full) (cd_axis w hx)
  exact residue_mul w hl nl (residue_refl w hx hl nl) tq (op_reassociate w xq qy yy) xq

#print axioms op_idempotent_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
