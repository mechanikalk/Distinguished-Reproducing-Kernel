import BZBack
import BZClasses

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


variable {g h A B E F G H J N R S T U V W Y Z : X}

/-- Compare both descriptions for this same member, including the
    actual image of every live chord and the possible negative classes. -/
def BZLaw (Q : X → X → Prop) (e o n q d c u A J : X) : Prop :=
  (∀ V B, BZPair Q e o n c u V B ↔
    ¬ SameRow Q V o ∧ BZDual Q e o A J V B ∧ BPSquare Q e o V) ∧
  (∀ x U r m, BYChord Q e o n c u x U r m →
    ∃ y W t V B, BYChord Q e o n c u y W t m ∧ ¬ SameRow Q x y ∧
      am_mul Q e o m m V ∧ IntrinsicSum Q W B U ∧ ¬ SameRow Q V o ∧
      BZDual Q e o A J V B) ∧
  (∀ V B r, BZDual Q e o A J V B → IntrinsicSum Q V r o →
    ¬ SameRow Q r o → ro_real_square Q e o r →
      (∃ g, rc_count Q e o g ∧ CountDvd Q e o g J ∧ BFBy Q e o g r) ∧
      ∀ p, CountPrime Q e o p → BFBy Q e o p r → CountDvd Q e o p q ∨ CountDvd Q e o p d) ∧
  (BZClass Q e o A J n → CountDvd Q e o n d)

theorem bz_law (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k) (qq : IntrinsicSum Q q q l)
    (cube : hs_cube Q e o d c) (hu : ZRational Q e o u)
    (nu : ¬ SameRow Q u o) (un : am_mul Q e o u n d)
    (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J)
    (prime : CountPrime Q e o n) (hd : rc_count Q e o d) :
    BZLaw Q e o n q d c u A J := by
  have image := fun V B => bz_image (V:=V) (B:=B) w kc lc hi hp pn two en nn qj qq cube hu nu un qd Ad
  refine ⟨image,?_,fun _ _ _ => bz_classes w two en hd qd Ad,bz_even w two en prime hd qd Ad⟩
  intro x U r m left
  obtain ⟨y,W,t,V,_,right,ne,_,mm,_⟩ :=
    by_turn w kc lc hi hp pn two en nn qj cube hu nu un left
  obtain ⟨B,wb⟩ := (an_group w).reversible.onto W U
  have out := (image V B).mp ⟨m,x,y,U,W,r,t,left,right,ne,mm,wb⟩
  exact ⟨y,W,t,V,B,right,ne,mm,wb,out.1,out.2.1⟩

#print axioms BZLaw
#print axioms bz_law
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
