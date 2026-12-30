import BLongMark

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

/-- Once the list is fixed, the error detects its length exactly. -/
theorem blong_length (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (marks : BCuList Q e o A B s H) (path : BORepeat Q e o (BUCoeff Q e o A B h) j G) :
    BVOutside Q e o (BLongAt Q e o A B H G) ↔ SameRow Q s j := by
  obtain ⟨d,sd⟩ := (an_group w).reversible.onto s j
  have gap := blong_gap w hA hB mask nh marks path sd
  have hj := (bo_layer w (bu_reading w hA hB mask).1 path).1
  have zero := bsg_zero w (bpo_diff w (.inl hj) (.inl (bsg_length marks)) (an_swap w sd))
  constructor
  · intro fit
    have eq := zero.mp (bv_map (bv_join w gap fit) (fun _ _ pair => pair.1.mp pair.2))
    exact (rc_add_zero w eq).mp sd
  intro sj
  have so := (rc_add_zero w (show SameRow Q o o from am_refl)).mpr sj
  exact bv_map (bv_join w gap (zero.mpr ((an_group w).cancel sd so am_refl)))
    (fun _ _ pair => pair.1.mpr pair.2)

/-- Read the length of an ordered selection using the signed
    discrepancy, without requesting its length from the selection. -/
theorem blong_rank (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BUIndependent Q e o A B i ↔
      ∃ s C H, BVPick Q e o A B s C H ∧ BVOutside Q e o (BLongAt Q e o A B H G) := by
  constructor
  · rintro ⟨C,chain⟩
    obtain ⟨H,pick⟩ := bv_pick chain
    exact ⟨i,C,H,pick,(blong_length w hA hB mask nh (bsg_marks w pick) path).mpr am_refl⟩
  rintro ⟨s,C,H,pick,fit⟩
  have si := (blong_length w hA hB mask nh (bsg_marks w pick) path).mp fit
  exact ⟨C,bu_index w (bv_forget w pick).1 si⟩

#print axioms blong_length
#print axioms blong_rank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
