import BHqRank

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

/-- At depth one there is no comparison of spans in the test.
    The pole at two and one fixed pair on the grids suffice. -/
theorem bhq_first (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) e G)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n) :
    BUIndependent Q e o A B e ↔
      ∃ x y, ZRational Q e o x ∧ ZRational Q e o y ∧ BPoAt Q e o n n x ∧
        BVOutside Q e o (BHqAt Q e o A B e (BVInsert Q (fun _ _ => False) x y) (BOTotal Q e o G)) := by
  constructor
  · intro ind
    obtain ⟨r,_,hn⟩ := cd_mul w ((bu_mask w hA hB).2 h mask).1 prime.1
    obtain ⟨s,rs⟩ := (an_group w).reversible.toProbeSum.total r e
    obtain ⟨x,⟨y,pt⟩,pole⟩ := (bpo_first w two prime hA hB mask nh hn rs).1.mp ind
    exact ⟨x,y,pt.1,pt.2.1,pole,(bhq_single w hA hB mask nh path pt.1 pt.2.1).mpr pt⟩
  rintro ⟨x,y,hx,hy,pole,yes⟩
  exact bpo_one w two prime hA hB
    ⟨x,⟨y,(bhq_single w hA hB mask nh path hx hy).mp yes⟩,pole⟩

#print axioms bhq_first
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
