import BHqStep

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

/-- Keep the very same signed reading when only the name of the
    depth changes. -/
theorem bhq_move (w : rw_marked Q e o f M D P)
    (path : BORepeat Q e o F i G) (ij : SameRow Q i j) : BORepeat Q e o F j G := by
  refine bo_last path (fun k H => SameRow Q k j → BORepeat Q e o F j H) ?_ ?_ ij
  · exact fun _ ko kj => bo_begin (am_trans (am_rev kj) ko)
  exact fun _ _ _ prev kl lj => bo_more prev ((ag_rows w am_refl am_refl lj).mp kl)

/-- The second difference at two fixes the depth of this exact
    table. At two the original coefficient is blank. -/
theorem bhq_depth (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n) :
    BGdJump Q e o (BOTotal Q e o G) n j ↔ SameRow Q i j := by
  obtain ⟨_,⟨r,er,_,rh⟩,_⟩ := (bu_mask w hA hB).2 h mask
  have cut := cd_move w rh ((an_group w).single er two) am_refl
  have blank : BUCoeff Q e o A B h n o := bu_at w prime (.inl ⟨cut,am_refl⟩) (am_null w)
  obtain ⟨u,nu,ui⟩ := (bo_index w two (bu_start am_refl am_refl) blank path).2
  have src := (bo_layer w (bu_reading w hA hB mask).1 path).2
  exact (bgd_jump w src prime nu).trans
    ⟨fun uj => am_trans (am_rev ui) uj,fun ij => am_trans ui ij⟩

/-- There is no supplied layer index in this test. Use the depth
    read from T both for the deletions and for the chain length. -/
def BHqRank (Q : X → X → Prop) (e o A B : X) (T : X → X → Prop) : Prop :=
  ∃ n j C, IntrinsicSum Q e e n ∧ CountPrime Q e o n ∧ BGdJump Q e o T n j ∧
    BHqChain Q e o A B j T j C

theorem bhq_rank (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BUIndependent Q e o A B i ↔ BHqRank Q e o A B (BOTotal Q e o G) := by
  constructor
  · rintro ⟨C,chain⟩
    obtain ⟨_,⟨n,two,prime,_⟩,_⟩ := (bu_mask w hA hB).2 h mask
    exact ⟨n,i,C,two,prime,(bhq_depth w hA hB mask path two prime).mpr am_refl,
      (bhq_chain w hA hB mask nh path).mpr chain⟩
  rintro ⟨n,j,C,two,prime,jump,chain⟩
  have ij := (bhq_depth w hA hB mask path two prime).mp jump
  have prev := (bhq_chain w hA hB mask nh (bhq_move w path ij)).mp chain
  exact ⟨C,bu_index w prev (am_rev ij)⟩

#print axioms bhq_move
#print axioms bhq_depth
#print axioms BHqRank
#print axioms bhq_rank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
