import BZfSeen
import BZfClassify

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

variable {a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ x₂ y₂ z₂ : X}
variable {F₄ G₄ H₄ : X → X → X → X → X → Prop}

variable {F₅ G₅ : X → X → X → X → X → X → Prop}

variable {C' D' t₁ s₁ i₁ j₁ u₁ v₁ : X}
variable {P₄ R₄ S₄ T₄ U₄ V₄ : X → X → X → X → X → Prop}

/-- The nonunit test is nonvacuous even when the totals fade. -/
theorem bzf_rank (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (hj : rc_count Q e o j) (hl : rc_count Q e o l) (sum : IntrinsicSum Q j l i) :
    BUIndependent Q e o A B i ↔
      ∃ C D F R, BVPick Q e o A B j C F ∧ BVPick Q e o A B l D R ∧
        ∀ T U I J, BYySub Q e o A B j C F T I → BYySub Q e o A B l D R U J →
          BZfSeen Q e o A B i r (fun x y => I x y ∨ J x y) G := by
  refine (byy_rank w hA hB mask nh path hj hl sum).trans ?_
  constructor
  · rintro ⟨C,D,F,R,left,right,all⟩
    refine ⟨C,D,F,R,left,right,?_⟩
    intro T U I J sub₁ sub₂
    have first := bsg_marks w sub₁.1
    have second := bsg_marks w sub₂.1
    exact (bzf_seen w hA hB mask nh path hr nr first second sum).mpr
      ((byy_match w hA hB mask nh path first second sum).mp (all T U I J sub₁ sub₂))
  rintro ⟨C,D,F,R,left,right,all⟩
  refine ⟨C,D,F,R,left,right,?_⟩
  intro T U I J sub₁ sub₂
  have first := bsg_marks w sub₁.1
  have second := bsg_marks w sub₂.1
  exact (byy_match w hA hB mask nh path first second sum).mpr
    ((bzf_seen w hA hB mask nh path hr nr first second sum).mp (all T U I J sub₁ sub₂))

/-- Both conditions are on the very same divisor row. The converse
    tests the unchanged picks as valid replacements as well. -/
theorem bzf_obstruction (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (hj : rc_count Q e o j) (hl : rc_count Q e o l) (sum : IntrinsicSum Q j l i) :
    BUIndependent Q e o A B i ∧ ¬ BOFades Q e o (BUCoeff Q e o A B h) i ↔
      ∃ C D F R, BVPick Q e o A B j C F ∧ BVPick Q e o A B l D R ∧
        ∀ T U I J, BYySub Q e o A B j C F T I → BYySub Q e o A B l D R U J →
          ¬ BZfMute Q e o A B i r (fun x y => I x y ∨ J x y) G i := by
  have test := bzf_rank w hA hB mask nh path hr nr hj hl sum
  constructor
  · rintro ⟨ind,bad⟩
    obtain ⟨C,D,F,R,left,right,all⟩ := test.mp ind
    refine ⟨C,D,F,R,left,right,?_⟩
    intro T U I J sub₁ sub₂
    have first := bsg_marks w sub₁.1
    have second := bsg_marks w sub₂.1
    exact (bzf_full w hA hB mask nh path hr nr first second sum).mpr
      ⟨(bzf_seen w hA hB mask nh path hr nr first second sum).mp (all T U I J sub₁ sub₂),bad⟩
  rintro ⟨C,D,F,R,left,right,all⟩
  have base := all C D F R ⟨left,fun _ hit => hit,o,o,fun _ _ hit => .inl hit⟩
    ⟨right,fun _ hit => hit,o,o,fun _ _ hit => .inl hit⟩
  have no := (bzf_full w hA hB mask nh path hr nr (bsg_marks w left)
    (bsg_marks w right) sum).mp base
  refine ⟨test.mpr ⟨C,D,F,R,left,right,?_⟩,no.2⟩
  intro T U I J sub₁ sub₂
  have first := bsg_marks w sub₁.1
  have second := bsg_marks w sub₂.1
  exact (bzf_seen w hA hB mask nh path hr nr first second sum).mpr
    ((bzf_full w hA hB mask nh path hr nr first second sum).mp (all T U I J sub₁ sub₂)).1

#print axioms bzf_rank
#print axioms bzf_obstruction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
