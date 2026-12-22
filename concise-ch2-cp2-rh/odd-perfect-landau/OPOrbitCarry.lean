import OPCarry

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

/-- The carry compares twice the reduced row at i with the sum of
    the reduced rows at i+1 and i+g. -/
def OPOrbitCarry (Q : X → X → Prop) (e o r z g t i d : X) : Prop :=
  ∃ j k a p q x y, IntrinsicSum Q i e j ∧ IntrinsicSum Q i g k ∧
    OPOrbitRow Q e o r z t i a ∧ OPOrbitRow Q e o r z t j p ∧
    OPOrbitRow Q e o r z t k q ∧ IntrinsicSum Q a a x ∧
    IntrinsicSum Q p q y ∧ OPCarry Q e o z x y d

/-- Both inputs to the carry comparison lie below twice the modulus. -/
theorem op_orbit_sum_below (w : rw_marked Q e o f M D P)
    (az : Smaller Q e o a z) (bz : Smaller Q e o b z)
    (ab : IntrinsicSum Q a b x) (zz : IntrinsicSum Q z z y) : Smaller Q e o x y := by
  obtain ⟨g,hg,ng,ag⟩ := az
  obtain ⟨h,hh,_,bh⟩ := bz
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨k,gh⟩ := plus g h
  obtain ⟨d,hd,de⟩ := (rc_cases hg).resolve_left ng
  obtain ⟨j,dh⟩ := plus d h
  have nk := roc_live w (count_add w hd hh dh)
    (bezout_translate w de (an_swap w dh) (an_swap w gh))
  exact ⟨k,count_add w hg hh gh,nk,raq_medial w ag bh ab gh zz⟩

/-- The two return laws determine one of the three possible carries. -/
theorem op_orbit_carry (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e m) (three : IntrinsicSum Q m e n)
    (hr : rc_count Q e o r) (hz : CountPrime Q e o z)
    (rg : rpow_at Q e o r g b) (rb : IntrinsicSum Q r b c) (cm : CongruentCount Q e o z c m)
    (ht : rc_count Q e o t) (hi : rc_count Q e o i) :
    ∃ d, rc_count Q e o d ∧ Smaller Q e o d n ∧ OPOrbitCarry Q e o r z g t i d := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨j,ie⟩ := plus i e
  obtain ⟨k,ig⟩ := plus i g
  obtain ⟨a,ia⟩ := op_orbit_row w hr hz ht hi
  obtain ⟨p,jp⟩ := op_orbit_row w hr hz ht (rc_succ hi ie)
  obtain ⟨q,kq⟩ := op_orbit_row w hr hz ht (count_add w hi (rpow_count rg) ig)
  obtain ⟨x,aa⟩ := plus a a
  obtain ⟨y,pq⟩ := plus p q
  obtain ⟨s,zz⟩ := plus z z
  have hx := count_add w ia.1 ia.1 aa
  have hy := count_add w jp.1 kq.1 pq
  have xs := op_orbit_sum_below w ia.2.1 ia.2.1 aa zz
  have ys := op_orbit_sum_below w jp.2.1 kq.2.1 pq zz
  have xy := op_orbit_average w two hz rb cm hr rg ie ig ht ia jp kq aa pq
  obtain ⟨d,hd,dn,carry⟩ := op_carry w two three hz hx hy zz xs ys xy
  exact ⟨d,hd,dn,j,k,a,p,q,x,y,ie,ig,ia,jp,kq,aa,pq,carry⟩

#print axioms OPOrbitCarry
#print axioms op_orbit_sum_below
#print axioms op_orbit_carry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
