import BPtStep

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

/-- The span and the earlier marks must come from one history. -/
theorem bpt_rank (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e j) (prime : CountPrime Q e o j)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (il : IntrinsicSum Q i e l) :
    BUIndependent Q e o A B l ↔ ∃ C F x, BVPick Q e o A B i C F ∧
      BULive Q e o A B x ∧ BPtStep Q e o A B h j C F G x := by
  have hi := (bo_layer w (bu_reading w hA hB mask).1 path).1
  refine (bu_advance w hi il).trans ⟨?_,?_⟩
  · rintro ⟨C,x,chain,live,interval⟩
    obtain ⟨F,pick⟩ := bv_pick chain
    exact ⟨C,F,x,pick,live,(bpt_step w two prime hA hB mask nh path pick live).mp
      ((bu_interval w (bu_closed w chain).2 live).mpr interval)⟩
  rintro ⟨C,F,x,pick,live,step⟩
  have chain := (bv_forget w pick).1
  exact ⟨C,x,chain,live,(bu_interval w (bu_closed w chain).2 live).mp
    ((bpt_step w two prime hA hB mask nh path pick live).mpr step)⟩

#print axioms bpt_rank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
