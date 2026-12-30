import BQTrace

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


variable {g h A B D' E F G H J N R S T U V W Y Z : X}
variable {C : X → X → X → X → X → X → X → X → X → X → Prop}

/-- Matching the unit-shift area to N selects a single displacement.
    At that displacement we read the old diagonal, its change, and
    the area at every shift of the same columns. -/
def BQArea (Q : X → X → Prop) (e o p N z T : X)
    (C : X → X → X → X → X → X → X → X → X → X → Prop) : Prop :=
  BIShift Q e o C z e N ∧
  (∀ s, Aligned Q e s → (BIShift Q e o C s e N ↔ SameRow Q s z)) ∧
  (∀ a b, HVAt Q C z z a b ↔ SameRow Q a T ∧ SameRow Q b e) ∧
  (∀ d, Aligned Q e d →
    (∃ F, BIShift Q e o C z d F) ∧
    ∀ x y r F, am_mul Q e o d d x → am_mul Q e o d T y → IntrinsicSum Q p x r →
      (BIShift Q e o C z d F ↔ IntrinsicSum Q F y r))

theorem bq_opposite (w : rw_marked Q e o f M D P) (Nz : IntrinsicSum Q N z o) :
    IntrinsicSum Q N s o ↔ SameRow Q s z :=
  ⟨fun ns => an_unique w ns Nz,fun sz => (ag_rows w am_refl sz am_refl).mpr Nz⟩

theorem bq_area (w : rw_marked Q e o f M D P)
    (rp : Aligned Q e p) (rz : Aligned Q e z)
    (ep : IntrinsicSum Q e p q) (qz : IntrinsicSum Q q z T)
    (Nz : IntrinsicSum Q N z o) :
    BQArea Q e o p N z T (HVNext Q e o (HVId e o) p) := by
  refine ⟨(bq_center w rp rz ep).mpr Nz,
    fun _ rs => (bq_center w rp rs ep).trans (bq_opposite w Nz),
    fun _ _ => bq_unique w rp rz ep qz,?_⟩
  intro d rd
  have law := fun x y r F => bq_shift (x:=x) (y:=y) (r:=r) (F:=F) w rp rz ep qz rd
  refine ⟨?_,law⟩
  obtain ⟨x,dd,_⟩ := am_total w rd d
  obtain ⟨y,dT,_⟩ := am_total w rd T
  obtain ⟨r,px⟩ := (an_group w).reversible.toProbeSum.total p x
  obtain ⟨F,yF⟩ := (an_group w).reversible.onto y r
  exact ⟨F,(law x y r F dd dT px).mpr (an_swap w yF)⟩

/-- Where the RH order is available, the same count selects the
    same polynomial for every realization of that order. -/
theorem bq_order (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hp : PrimeEquation Q e o i a) (pn : NormAt Q e o a p)
    (seq : HVSequence Q e o i a C) (rz : Aligned Q e z)
    (ep : IntrinsicSum Q e p q) (qz : IntrinsicSum Q q z T)
    (Nz : IntrinsicSum Q N z o) :
    BQArea Q e o p N z T C := by
  have val := bsd_prime_trial w hi hp pn ep rz qz seq
  refine ⟨(bd_center w hi hp pn seq rz).mpr (an_swap w Nz),?_,
    fun _ _ => hv_unique w seq val,?_⟩
  · intro s rs
    refine (bd_center w hi hp pn seq rs).trans ?_
    exact Iff.trans ⟨fun h => an_swap w h,fun h => an_swap w h⟩ (bq_opposite w Nz)
  intro d rd
  obtain ⟨m,read⟩ := bi_shift_total w hi seq rz rd
  refine ⟨⟨m,read⟩,?_⟩
  intro x y r F dd dT px
  refine ⟨bi_shift w hi seq pn rd val dd dT px,?_⟩
  intro Fy
  have my := bi_shift w hi seq pn rd val dd dT px read
  have mF := (an_group w).cancel (an_swap w my) (an_swap w Fy) am_refl
  obtain ⟨_,_,_,_,_,_,_,_,_,_,path,first,last,area⟩ := read
  exact ⟨_,_,_,_,_,_,_,_,_,_,path,first,last,bi_area_row w area mF⟩

#print axioms BQArea
#print axioms bq_opposite
#print axioms bq_area
#print axioms bq_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
