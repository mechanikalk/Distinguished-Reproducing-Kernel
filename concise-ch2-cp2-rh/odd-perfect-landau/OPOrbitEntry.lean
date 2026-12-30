import OPOrbitResidues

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


/-- The contribution at (i,j) is s^i r^j. Its class modulo q
    is that of r^(Li+j) when s agrees with r^L. -/
theorem op_orbit_entry {L : X} (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (hq : CountPrime Q e o q) (hs : rc_count Q e o s)
    (rv : rpow_at Q e o r L v) (sv : CongruentCount Q e o q s v)
    (hi : rc_count Q e o i) (hj : rc_count Q e o j)
    (li : am_mul Q e o L i a) (aj : IntrinsicSum Q a j b) :
    ∃ u y z c, rpow_at Q e o s i u ∧ rpow_at Q e o r j y ∧ am_mul Q e o u y z ∧
      rpow_at Q e o r b c ∧ CongruentCount Q e o q z c := by
  obtain ⟨u,_,si,_⟩ := rpow_total w (cd_axis w hs) hi
  obtain ⟨y,_,rj,_⟩ := rpow_total w (cd_axis w hr.1) hj
  obtain ⟨l,_,vi,_⟩ := rpow_total w (rpow_axis w rv) hi
  have hy := op_period_power_count w hr.1 rj
  obtain ⟨z,_,uy⟩ := cd_mul w (op_period_power_count w hs si) hy
  have ra := op_iterated_power w rv vi li
  obtain ⟨c,_,ly⟩ := cd_mul w (op_period_power_count w hr.1 ra) hy
  exact ⟨u,y,z,c,si,rj,uy,(rpow_add_iff w ra rj aj).mpr ly,
    residue_mul_right w hq.1 hq.2.1
      (op_orbit_raise w hq (op_period_power_count w hr.1 rv) sv si vi) hy uy ly⟩

#print axioms op_orbit_entry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
