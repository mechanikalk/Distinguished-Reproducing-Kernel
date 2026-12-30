import OPExactFour

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Extending the exponent of a fixed prime cannot lower its divisor sum.
    Both geometric comparisons have the same positive multiplier. -/
theorem op_scan_longer (w : rw_marked Q e o f M D P)
    (hq : CountPrime Q e o q) (small : rpow_at Q e o q i x)
    (big : rpow_at Q e o q j y) (left : DivisorRead Q e o x c a)
    (right : DivisorRead Q e o y h b) (ij : Within Q e o i j) : Within Q e o a b := by
  obtain ⟨hx,_,ha⟩ := count_read_counts w left.2
  obtain ⟨hy,_,hb⟩ := count_read_counts w right.2
  obtain ⟨k,hk,ik⟩ := ij
  obtain ⟨z,_,qk,_⟩ := rpow_total w (cd_axis w hq.1) hk
  have div : CountDvd Q e o x y :=
    ⟨z,op_period_power_count w hq.1 qk,(rpow_add_iff w small qk ik).mp big⟩
  obtain ⟨u,_,qx⟩ := cd_mul w hq.1 hx
  obtain ⟨v,_,qy⟩ := cd_mul w hq.1 hy
  have uv := op_within_mul w hq.1 (divisor_within w hx right.1 div) qx qy
  obtain ⟨m,hm,me⟩ := (rc_cases hq.1).resolve_left hq.2.1
  have nm : ¬ SameRow Q m o := fun mo =>
    hq.2.2.1 (am_rev ((rc_add_zero w mo).mp (an_swap w me)))
  obtain ⟨r,_,ma⟩ := cd_mul w hm ha
  obtain ⟨s,_,mb⟩ := cd_mul w hm hb
  have re := op_geometric w hq small left me qx ma
  have se := op_geometric w hq big right me qy mb
  have rs := (op_shift w (an_swap w re) (an_swap w se)).mp uv
  exact (op_bound w ha hb).resolve_right
    (fun ba => read_no_back w (op_growth_three_scale w hm nm ba mb ma) rs)

#print axioms op_scan_longer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
