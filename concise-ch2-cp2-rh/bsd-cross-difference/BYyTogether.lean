import BYyRank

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

/-- Growth at the successful prime of the very same pair. No further
    exclusion or alternate path is needed for this equivalence. -/
theorem byy_value (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) k G)
    (first : BCuList Q e o A B i F) (second : BCuList Q e o A B j R)
    (sum : IntrinsicSum Q i j k)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (hit : BYyHit Q e o A B p k (fun x y => F x y ∨ R x y) G) :
    BYySmall Q e o (BMvRead Q e o A B p k (fun x y => F x y ∨ R x y) G) ↔
      BOFades Q e o (BUCoeff Q e o A B h) k := by
  obtain ⟨g,_,ph⟩ := cd_mul w hp.1 ((bu_mask w hA hB).2 h mask).1
  obtain ⟨H,right⟩ := bo_supply (F:=BUCoeff Q e o A B g)
    (bo_layer w (bu_reading w hA hB mask).1 path).1
  obtain ⟨_,_,_,_,_,_,_,_,force⟩ := byy_test w hA hB mask nh path hp keep ph right first second sum
  exact (force hit).2

/-- Put both requirements on one actual signed output. In particular
    the quantifiers over replacements include the original picks. -/
theorem byy_together (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) k G)
    (hi : rc_count Q e o i) (hj : rc_count Q e o j) (sum : IntrinsicSum Q i j k) :
    (BUIndependent Q e o A B k ∧ BOFades Q e o (BUCoeff Q e o A B h) k) ↔
      ∃ C D F R, BVPick Q e o A B i C F ∧ BVPick Q e o A B j D R ∧
        ∀ T U I J, BYySub Q e o A B i C F T I → BYySub Q e o A B j D R U J →
          ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p h ∧
            BYyHit Q e o A B p k (fun x y => I x y ∨ J x y) G ∧
            BYySmall Q e o (BMvRead Q e o A B p k (fun x y => I x y ∨ J x y) G) := by
  have rank := byy_rank w hA hB mask nh path hi hj sum
  constructor
  · rintro ⟨ind,fade⟩
    obtain ⟨C,D,F,R,first,second,test⟩ := rank.mp ind
    refine ⟨C,D,F,R,first,second,?_⟩
    intro T U I J left right
    obtain ⟨p,hp,keep,hit⟩ := test T U I J left right
    exact ⟨p,hp,keep,hit,(byy_value w hA hB mask nh path (bsg_marks w left.1)
      (bsg_marks w right.1) sum hp keep hit).mpr fade⟩
  rintro ⟨C,D,F,R,first,second,test⟩
  refine ⟨rank.mpr ⟨C,D,F,R,first,second,?_⟩,?_⟩
  · intro T U I J left right
    obtain ⟨p,hp,keep,hit,_⟩ := test T U I J left right
    exact ⟨p,hp,keep,hit⟩
  obtain ⟨_,hp,keep,hit,small⟩ := test C D F R
    ⟨first,fun _ h => h,e,e,fun _ _ h => .inl h⟩ ⟨second,fun _ h => h,e,e,fun _ _ h => .inl h⟩
  exact (byy_value w hA hB mask nh path (bsg_marks w first)
    (bsg_marks w second) sum hp keep hit).mp small

#print axioms byy_value
#print axioms byy_together
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
