import BIEuler
import BSDCoefficient

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}


variable {g h A B C' D' E F G H J R S T U V W Y Z : X}

variable {C : X → X → X → X → X → X → X → X → X → X → Prop}

/-- The area at the unit shift determines the entire displacement,
    even before specializing it to the zero of the selected trace. -/
theorem bd_center (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (seq : HVSequence Q e o i p C) (rz : Aligned Q e z) :
    BIShift Q e o C z e b ↔ IntrinsicSum Q z b o := by
  have grp := an_group w
  obtain ⟨q,en⟩ := grp.reversible.toProbeSum.total e n
  obtain ⟨c,qz⟩ := grp.reversible.toProbeSum.total q z
  have val := bsd_prime_trial w hi hp pn en rz qz seq
  have neg : ∀ d, BIShift Q e o C z e d → IntrinsicSum Q z d o := by
    intro d read
    have dc := bi_shift w hi seq pn am_unit val am_one_left am_one_left (an_swap w en) read
    exact an_swap w (az_difference w (an_swap w dc)
      ((grp.reversible.toProbeSum.zero (ra_origin w) q).2) qz)
  refine ⟨neg b,?_⟩
  intro zb
  obtain ⟨d,read⟩ := bi_shift_total w hi seq rz am_unit
  have db := an_unique w (neg d read) zb
  obtain ⟨_,_,_,_,_,_,_,_,_,_,path,first,last,area⟩ := read
  exact ⟨_,_,_,_,_,_,_,_,_,_,path,first,last,bi_area_row w area db⟩

#print axioms bd_center
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
