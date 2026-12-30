import BYyMatch
import BYyPick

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Each replacement is tested on the very same layer G. A prime
    can depend on the replacement. -/
def BYyChecks (Q : X → X → Prop) (e o A B h i j k : X) (G : X → X → Prop)
    (C D : X → Prop) (F R : X → X → Prop) : Prop :=
  ∀ T U I J, BYySub Q e o A B i C F T I → BYySub Q e o A B j D R U J →
    BYyFit Q e o A B h k (fun x y => I x y ∨ J x y) G

theorem byy_checks (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) k G)
    (first : BVPick Q e o A B i C F) (second : BVPick Q e o A B j H' R)
    (sum : IntrinsicSum Q i j k) :
    BYyChecks Q e o A B h i j k G C H' F R ↔ ∀ z, H' z → ¬ C z := by
  have apart := byy_apart w hA hB mask nh first second
  constructor
  · intro tests
    apply apart.mpr
    intro T U I J left right
    exact (byy_match w hA hB mask nh path (bsg_marks w left.1)
      (bsg_marks w right.1) sum).mp (tests T U I J left right)
  intro disjoint T U I J left right
  exact (byy_match w hA hB mask nh path (bsg_marks w left.1)
    (bsg_marks w right.1) sum).mpr (apart.mp disjoint T U I J left right)

/-- Independence at the combined depth is detected using readings at
    that depth. The two picks need only be independent separately. -/
theorem byy_rank (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) k G)
    (hi : rc_count Q e o i) (hj : rc_count Q e o j) (sum : IntrinsicSum Q i j k) :
    BUIndependent Q e o A B k ↔
      ∃ C D F R, BVPick Q e o A B i C F ∧ BVPick Q e o A B j D R ∧
        BYyChecks Q e o A B h i j k G C D F R := by
  constructor
  · rintro ⟨_,chain⟩
    obtain ⟨_,_,first,second,apart,_⟩ := byx_split w hA hB mask nh hi hj sum chain
    obtain ⟨F,left⟩ := bv_pick first
    obtain ⟨R,right⟩ := bv_pick second
    exact ⟨_,_,F,R,left,right,(byy_checks w hA hB mask nh path left right sum).mpr apart⟩
  rintro ⟨C,T,F,R,left,right,checks⟩
  have apart := (byy_checks w hA hB mask nh path left right sum).mp checks
  obtain ⟨U,chain,_⟩ := byx_add w hA hB mask nh (bv_forget w left).1
    (bv_forget w right).1 apart sum
  exact ⟨U,chain⟩

#print axioms BYyChecks
#print axioms byy_checks
#print axioms byy_rank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
