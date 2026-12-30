import BYxUniform
import BYxSplit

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

/-- At a fixed reading, two shorter selections suffice if and only
    if the common response disappears with a cutoff before the prime.
    Neither selection is required to pass a test over the other one. -/
theorem byx_rank (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (across : BYpAcross Q e o A B i (fun _ _ => False) G l)
    (hs : rc_count Q e o s) (ht : rc_count Q e o t) (sum : IntrinsicSum Q s t k) :
    BUIndependent Q e o A B k ↔
      ∃ C H, BZkChain Q e o (BYpSpan Q e o A B i (fun _ _ => False) G) s C ∧
        BZkChain Q e o (BYpSpan Q e o A B i (fun _ _ => False) G) t H ∧
        BYxUniform Q e o A B i G C H := by
  obtain ⟨hi,data⟩ := bo_layer w (bu_reading w hA hB mask).1 path
  have marks := bcu_empty (Q:=Q) (e:=e) (A:=A) (B:=B) (s:=o) (o:=o) am_refl
  have obs := fun V z => byp_span (C:=V) (z:=z) w hA hB data hi marks across
  constructor
  · rintro ⟨_,chain⟩
    obtain ⟨_,_,first,second,apart,_⟩ := byx_split w hA hB mask nh hs ht sum chain
    obtain ⟨C,left,one⟩ := bzk_lift w hA hB obs first
    obtain ⟨H,right,two⟩ := bzk_lift w hA hB obs second
    refine ⟨C,H,left,right,(byx_uniform w hA hB mask path across).mpr ?_⟩
    intro z hz cz
    exact apart z ((two z).mp ((obs H z).mpr hz)) ((one z).mp ((obs C z).mpr cz))
  rintro ⟨C,H,left,right,test⟩
  obtain ⟨S,first,one⟩ := bzk_restore w hA hB obs left
  obtain ⟨T,second,two⟩ := bzk_restore w hA hB obs right
  have apart := (byx_uniform w hA hB mask path across).mp test
  obtain ⟨_,chain,_⟩ := byx_add w hA hB mask nh first second
    (fun z tz sz => apart z ((obs H z).mp ((two z).mpr tz))
      ((obs C z).mp ((one z).mpr sz))) sum
  exact ⟨_,chain⟩

#print axioms byx_rank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
