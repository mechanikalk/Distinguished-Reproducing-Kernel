import OPSpecial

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

/-- For a complete chain with even reading 2r, a single v must
    solve both complementary equations. Conversely this witness at
    the two smaller scans forces perfection on the original endpoint. -/
theorem op_exchange (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k a)
    (am : am_mul Q e o a m n) (free : ¬ CountDvd Q e o p m)
    (power : DivisorRead Q e o a h b) (base : DivisorRead Q e o m j u)
    (read : DivisorRead Q e o n c s) (hr : rc_count Q e o r) (dr : am_mul Q e o d r b) :
    IntrinsicSum Q n n s ↔
      ∃ v, rc_count Q e o v ∧ am_mul Q e o a v u ∧ am_mul Q e o r v m := by
  have hn := (count_read_counts w read.2).1
  have hm := (count_read_counts w base.2).1
  have hu := (count_read_counts w base.2).2.2
  have hb := (count_read_counts w power.2).2.2
  obtain ⟨nb,bu⟩ := op_chain_product w hp pow free am power base read
  constructor
  · intro perfect
    have an' : CountDvd Q e o a n := ⟨m,hm,am⟩
    obtain ⟨v,hv,av⟩ := op_power_cancel w hp pow hb hu nb bu (cd_add w an' an' perfect)
    exact ⟨v,hv,av,(op_balance w two power.1 hn hr hv am dr av bu).mp perfect⟩
  rintro ⟨v,hv,av,rv⟩
  exact (op_balance w two power.1 hn hr hv am dr av bu).mpr rv

#print axioms op_exchange
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
