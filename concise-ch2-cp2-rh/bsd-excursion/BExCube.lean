import BExJoint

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- The comparison of directions with all their corners is available
    even when the selection cannot be extended. Whenever a further
    free point is given, the disjoint family can be compared at those
    same primes, including every single insertion from the corners. -/
def BExCube (Q : X → X → Prop) (e o n t A B h i : X) (G : X → X → Prop) : Prop :=
  ∀ J V, BVPick Q e o A B i J V →
    ∃ H s l, BCuCorners Q e o A B i J V H ∧ BCuList Q e o A B s H ∧
      IntrinsicSum Q s e l ∧ rpow_at Q e o n i l ∧ (∀ a b, V a b → H a b) ∧
      (∀ r, rc_count Q e o r → BVOutside Q e o (BExJoint Q e o A B h i s V H G r)) ∧
      ∀ C x, BUClosed Q e o A B C → BULive Q e o A B x → BUFree Q e o A B C x →
        ∃ F, BCuList Q e o A B s F ∧ BSgInside Q e o A B n t C x F ∧
          (∀ a b, H a b → BCuFresh Q F a b) ∧
          ∀ I W S r, BORepeat Q e o (BUCoeff Q e o A B h) l I →
            BInStack Q e o (BAOnes Q e) i W → BInStack Q e o (BUCoeff Q e o A B h) i S →
            rc_count Q e o r →
            BVOutside Q e o (fun p => BSgCompare Q e o A B H F I p ∧
              BSzGrid Q e o A B h i l H W S p ∧ BSzGrid Q e o A B h i l F W S p ∧
              BExJoint Q e o A B h i s V H G r p)

theorem bex_cube (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (reach : BInReach Q e o A B n t) : BExCube Q e o n t A B h i G := by
  intro J V pick
  obtain ⟨H,s,l,corners,list,sl,pow,sub,more⟩ := bsg_cube w two prime hA hB mask nh reach i J V pick
  have joint := fun r (hr : rc_count Q e o r) =>
    bex_joint w hA hB mask nh path (bsg_marks w pick) list hr
  refine ⟨H,s,l,corners,list,sl,pow,sub,joint,?_⟩
  intro C x old pt free
  obtain ⟨F,marks,inside,apart,all⟩ := more C x old pt free
  refine ⟨F,marks,inside,apart,?_⟩
  intro I W S r il stack pass hr
  refine bv_map (bv_join w (all I W S G r il stack pass path hr) (joint r hr)) ?_
  rintro p _ ⟨⟨compare,left,right,_⟩,same⟩
  exact ⟨compare,left,right,same⟩

#print axioms BExCube
#print axioms bex_cube
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
