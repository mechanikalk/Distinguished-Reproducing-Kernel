import BSxSample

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

/-- Choose a visible generator without changing the requested
    number of enlargements. Every comparison uses this coefficient. -/
theorem bsx_rank (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e j) (prime : CountPrime Q e o j)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (il : IntrinsicSum Q i e l)
    (next : BORepeat Q e o (BUCoeff Q e o A B h) l H) :
    BUIndependent Q e o A B l ↔
      ∃ C F u y, BVPick Q e o A B i C F ∧ BSxStep Q e o A B h j C F G H u y := by
  have hi := (bo_layer w (bu_reading w hA hB mask).1 path).1
  constructor
  · intro ind
    obtain ⟨C,x,chain,live,interval⟩ := (bu_advance w hi il).mp ind
    have old := (bu_closed w chain).2
    obtain ⟨F,pick⟩ := bv_pick chain
    obtain ⟨_,list,sub⟩ := bv_forget w pick
    obtain ⟨u,⟨⟨y,pt⟩,pole⟩,_,free⟩ := bpo_span w two prime hA hB mask nh old live
      ((bu_interval w old live).mpr interval)
    have new : BVFresh Q F u := fun a b hit ua =>
      free.1 (old.2.1 a u (sub a b hit) (am_rev ua))
    exact ⟨C,F,u,y,pick,(bsx_step w two prime hA hB mask nh path il next list old).mpr
      ⟨bpt_fixed w two prime hA hB mask nh path list pt new pole,free⟩⟩
  rintro ⟨C,F,u,y,pick,step⟩
  have seen := step.1.1
  have free := bsx_free w prime step
  exact ⟨_,bu_more (bv_forget w pick).1 il ⟨y,(bpt_recover w two prime hA hB seen).1⟩ free⟩

#print axioms bsx_rank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
