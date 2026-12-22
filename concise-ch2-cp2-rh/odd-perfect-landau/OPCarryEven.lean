import OPEvenReturn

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

/-- An even prime is two. Its positive power y is already even,
    and the geometric sum gives r+1 = y+y. -/
theorem op_carry_even (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hq : CountPrime Q e o q)
    (dq : CountDvd Q e o d q) (qj : rpow_at Q e o q j y)
    (nj : ¬ SameRow Q j o) (left : DivisorRead Q e o y i v)
    (vr : SameRow Q v r) (re : IntrinsicSum Q r e t) :
    ∃ c, rc_count Q e o c ∧ IntrinsicSum Q c c t ∧ CountDvd Q e o d c := by
  have hd := rc_succ (count_one w) two
  have ne : ¬ SameRow Q d e := fun de => am_one_live w (rc_injective w two
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de)
  obtain ⟨k,hk,dk⟩ := id dq
  have ke := (hq.2.2.2 d k hd hk dk).resolve_left ne
  have qd := am_congr w dk (am_one_right w (cd_axis w hd)) am_refl ke
  have eq := (ag_rows w am_refl am_refl qd).mpr two
  have hy := (count_read_counts w left.2).1
  have qy := (multiplicity_support w hq ((multiplicity_power w hq qj q).1 am_refl)).mpr nj
  obtain ⟨s,_,qs⟩ := cd_mul w hq.1 hy
  have ve := op_geometric w hq qj left eq qs am_one_left
  have st := (an_group w).single ((ag_rows w vr am_refl am_refl).mp ve) re
  exact ⟨y,hy,(ri_double w two).mp (am_move w qs qd am_refl st),cd_trans w dq qy⟩

#print axioms op_carry_even
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
