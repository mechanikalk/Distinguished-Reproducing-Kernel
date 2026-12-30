import OPOrbitRow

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

/-- A power returning to one gives an actual period, including
    for the least representative chosen at the first index. -/
theorem op_orbit_period (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (hz : CountPrime Q e o z)
    (ra : rpow_at Q e o r a p) (pe : CongruentCount Q e o z p e)
    (ht : rc_count Q e o t) (ij : IntrinsicSum Q i a j)
    (row : OPOrbitRow Q e o r z t i x) : OPOrbitRow Q e o r z t j x := by
  obtain ⟨hx,xz,b,c,ri,tb,xc⟩ := row
  have hb := op_period_power_count w hr ri
  have hp := op_period_power_count w hr ra
  obtain ⟨d,hd,bp⟩ := cd_mul w hb hp
  obtain ⟨k,_,td⟩ := cd_mul w ht hd
  have cp := am_compose w tb bp td
  have hc := count_mul w ht hb tb
  have ck := residue_mul_right w hz.1 hz.2.1 (residue_symm pe) hc am_one_left
    (aq_comm w cp (cd_axis w hp))
  exact ⟨hx,xz,d,k,rpow_add w ri ra ij bp,td,residue_trans w hz.1 xc ck⟩

/-- Extend a reading on the first a indices by the exact return. -/
theorem op_orbit_extend (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o) (F : X → Prop)
    (first : ∀ i, rc_count Q e o i → Smaller Q e o i a → F i)
    (period : ∀ i j, rc_count Q e o i → IntrinsicSum Q i a j → F i → F j)
    (hj : rc_count Q e o j) : F j := by
  refine row_count_descent w F ?_ hj
  intro i hi ih
  rcases op_bound w ha hi with ⟨k,hk,ak⟩|ia
  · exact period k i hk (an_swap w ak) (ih k hk ⟨a,ha,na,an_swap w ak⟩)
  exact first i hi ia

#print axioms op_orbit_period
#print axioms op_orbit_extend
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
