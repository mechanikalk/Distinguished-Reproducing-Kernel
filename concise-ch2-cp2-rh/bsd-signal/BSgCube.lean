import BSgProbe
import BSgSlices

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

/-- Fix the actual corners before choosing the second list. The second
    list can be taken entirely from one adjoining over C. The prime is
    common to both grids, the insertion tests and the slice comparison. -/
def BSgCube (Q : X → X → Prop) (e o n t A B h : X) : Prop :=
  ∀ i J V, BVPick Q e o A B i J V →
    ∃ H k l, BCuCorners Q e o A B i J V H ∧ BCuList Q e o A B k H ∧
      IntrinsicSum Q k e l ∧ rpow_at Q e o n i l ∧ (∀ a b, V a b → H a b) ∧
      ∀ C x, BUClosed Q e o A B C → BULive Q e o A B x → BUFree Q e o A B C x →
        ∃ F, BCuList Q e o A B k F ∧ BSgInside Q e o A B n t C x F ∧
          (∀ a b, H a b → BCuFresh Q F a b) ∧
          ∀ G W S R r, BORepeat Q e o (BUCoeff Q e o A B h) l G →
            BInStack Q e o (BAOnes Q e) i W → BInStack Q e o (BUCoeff Q e o A B h) i S →
            BORepeat Q e o (BUCoeff Q e o A B h) i R → rc_count Q e o r →
            BVOutside Q e o (fun p => BSgCompare Q e o A B H F G p ∧
              BSzGrid Q e o A B h i l H W S p ∧ BSzGrid Q e o A B h i l F W S p ∧
              BSgMoving Q e o (BUCoeff Q e o A B h) R i r p)

theorem bsg_cube (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (reach : BInReach Q e o A B n t) :
    BSgCube Q e o n t A B h := by
  intro i J V pick
  obtain ⟨H,k,l,corners,marks,kl,pow,sub,_⟩ := bcu_joint w hA hB mask nh pick n two
  refine ⟨H,k,l,corners,marks,kl,pow,sub,?_⟩
  intro C x old pt free
  obtain ⟨F,list,inside,away⟩ := bsg_avoid w reach old (bsg_length marks) marks pt free
  refine ⟨F,list,inside,away,?_⟩
  intro G W S R r path stack pass atI hr
  exact bv_join w (bsg_compare w hA hB mask nh path kl marks list away)
    (bv_join w (bsz_cube w two prime hA hB mask nh pass stack marks kl pow)
      (bv_join w (bsz_cube w two prime hA hB mask nh pass stack list kl pow)
        (bsg_moving w hA hB mask nh atI hr)))

#print axioms BSgCube
#print axioms bsg_cube
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
