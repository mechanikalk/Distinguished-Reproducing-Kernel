import OPShiftLandau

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


/-- For g+2=r use r−1=g+1 in the geometric reading. The sum
    r·A + g is exactly (g+1)(P'+1), hence it contains every
    divisor of the half z, with its full multiplicity. -/
theorem op_orbit_sign_lock {A P' R Y : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r)
    (hg : rc_count Q e o g) (dg : IntrinsicSum Q d g r)
    (pow : rpow_at Q e o r k A) (first : DivisorRead Q e o A i P')
    (pe : IntrinsicSum Q P' e n) (zz : IntrinsicSum Q z z n)
    (yz : CountDvd Q e o Y z) (ra : am_mul Q e o r A R) :
    ∃ m, IntrinsicSum Q R g m ∧ CountDvd Q e o Y m := by
  obtain ⟨j,ge⟩ := (an_group w).reversible.toProbeSum.total g e
  have je := an_swap w (az_rotate w two (an_swap w ge) dg)
  have hj := rc_succ hg ge
  have hp := (count_read_counts w first.2).2.2
  obtain ⟨s,_,jp⟩ := cd_mul w hj hp
  obtain ⟨m,_,jn⟩ := cd_mul w hj (rc_succ hp pe)
  have se := op_geometric w hr pow first je ra jp
  have sj := ag_distrib w pe jp (am_one_right w (cd_axis w hj)) jn
  have gr := az_rotate w ge (an_swap w se) (an_swap w sj)
  have nm : CountDvd Q e o n m := ⟨j,hj,aq_comm w jn (cd_axis w (rc_succ hp pe))⟩
  exact ⟨m,an_swap w gr,cd_trans w (cd_add w yz yz zz) nm⟩

#print axioms op_orbit_sign_lock
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
