import OPContactTest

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

/-- For every mark and every group sharing its reading, a single
    prime divisor of y must occur on both sides of every pair and
    triangle test. The reading only identifies the group. -/
def OPDistanceContact (Q : X → X → Prop) (e o d b T : X) (R : X → Prop) (y : X) : Prop :=
  ∀ p, R p → ∀ (S : X → Prop) (Y : X), OPRowProduct Q e o S T Y →
    (∃ q, OPNestRead Q e o d b p q ∧ ∀ a, S a → OPNestRead Q e o d b a q) →
    ∃ c, CountPrime Q e o c ∧ CountDvd Q e o c y ∧
      (∀ h r s, OPSpacingPair Q e o d b S h r s → CountDvd Q e o c r ∧ CountDvd Q e o c s) ∧
      ∀ h k r s, OPSpacingTriangle Q e o d b S h k r s →
        CountDvd Q e o c r ∧ CountDvd Q e o c s

/-- Either collection of distances tests a proposed divisor exactly.
    The witnesses in the family rule out an empty collection. -/
theorem op_contact_distance_tests {S : X → Prop} (w : rw_marked Q e o f M D P)
    (family : OPSpacingFamily Q e o d b S q) (hc : rc_count Q e o c) :
    ((∀ h r s, OPSpacingPair Q e o d b S h r s → CountDvd Q e o c r ∧ CountDvd Q e o c s) ↔
      CountDvd Q e o c q) ∧
    ((∀ h k r s, OPSpacingTriangle Q e o d b S h k r s →
      CountDvd Q e o c r ∧ CountDvd Q e o c s) ↔ CountDvd Q e o c q) := by
  obtain ⟨⟨h,r,s,pair⟩,⟨i,k,x,z,triangle⟩,pairs,triangles,_⟩ := family
  have test : ∀ a n, CountGCD Q e o a n q →
      (CountDvd Q e o c a ∧ CountDvd Q e o c n ↔ CountDvd Q e o c q) := by
    intro a n gcd
    exact ⟨fun hit => count_greatest w gcd hc hit.1 hit.2,
      fun cq => ⟨cd_trans w cq gcd.2.1,cd_trans w cq gcd.2.2.1⟩⟩
  exact ⟨⟨fun all => (test r s (pairs h r s pair).1).mp (all h r s pair),
    fun cq l a n hit => (test a n (pairs l a n hit).1).mpr cq⟩,
    ⟨fun all => (test x z (triangles i k x z triangle).1).mp (all i k x z triangle),
      fun cq l m a n hit => (test a n (triangles l m a n hit).1).mpr cq⟩⟩

/-- Each selected mark supplies a group. Its shared reading is
    unique up to rows, and every other group at the mark yields
    the same divisibility tests. -/
theorem op_contact_distances {T A C L V : X} {R : X → Prop} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hb : rc_count Q e o b) (dt : Smaller Q e o d T)
    (pick : ∀ p, R p → ∃ q, OPChorusEntry Q e o d b T A C j L z V v p q) :
    OPDistanceContact Q e o d b T R y ↔ OPDivisorContact Q e o d b R y := by
  constructor
  · intro test p q rp read
    obtain ⟨i,ri,_,_,_,S,Y,_,prod,group,_⟩ := pick p rp
    have all : ∀ a, S a → OPNestRead Q e o d b a i := fun a sa => (group a sa).1
    obtain ⟨c,hc,cy,pairs,_⟩ := test p rp S Y prod ⟨i,ri,all⟩
    have family := op_spacing_family w two hb ri.2.1 prod dt all
    have ci := (op_contact_distance_tests w family hc.1).1.mp pairs
    exact ⟨c,hc,cd_move w ci am_refl (op_nest_same w two am_refl ri read),cy⟩
  rintro contact p rp S Y prod ⟨q,read,all⟩
  obtain ⟨c,hc,cq,cy⟩ := contact p q rp read
  have family := op_spacing_family w two hb read.2.1 prod dt all
  obtain ⟨pairs,triangles⟩ := op_contact_distance_tests w family hc.1
  exact ⟨c,hc,cy,pairs.mpr cq,triangles.mpr cq⟩

#print axioms OPDistanceContact
#print axioms op_contact_distance_tests
#print axioms op_contact_distances
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
