import BAmTest
import BAmPair
import BAmList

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

/-- Put both statements on one selection. Even with its last point
    fixed and both signs present at almost every prime, the entire
    growth comparison can be made where both signs return on
    earlier grids and neither returns at any larger grid. -/
theorem bam_joint (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ij : IntrinsicSum Q i e j)
    (hd : CountPrime Q e o d) (cut : CountDvd Q e o d h)
    (tri : BOTotal Q e o (BAOnes Q e) j r) :
    BUIndependent Q e o A B j ↔
    ∃ C F x y z k, BVPick Q e o A B i C F ∧ BUFree Q e o A B C x ∧
      BUPoint Q e o A B x y ∧ ¬ Whole Q e o y ∧ IntrinsicSum Q y z o ∧
      rc_count Q e o k ∧
      (∀ t, rc_count Q e o t → BVOutside Q e o (fun p =>
        ∃ b r a l m i₁ j₁, Within Q e o t b ∧ Within Q e o t r ∧ IntrinsicSum Q b r p ∧
          IntrinsicSum Q l e i₁ ∧ IntrinsicSum Q m e j₁ ∧
          BVCell Q e o p x y i₁ ∧ BVCell Q e o p x z j₁ ∧ ¬ SameRow Q i₁ j₁ ∧
          BOrLoss Q e o A B h F G b p a l ∧ BOrLoss Q e o A B h F G r p a m ∧
          (∀ u v, rc_count Q e o u → am_mul Q e o u b v → Within Q e o v p → Within Q e o u k) ∧
          (∀ u v, rc_count Q e o u → am_mul Q e o u r v → Within Q e o v p → Within Q e o u k))) ∧
      ∃ a₁ m₁ b₁, rc_count Q e o a₁ ∧ rc_count Q e o m₁ ∧ ¬ SameRow Q m₁ o ∧
        rc_count Q e o b₁ ∧
        CountDvd Q e o h m₁ ∧
        (∀ X₀ Y₀, BVInsert Q F x y X₀ Y₀ →
          ∃ q₁ q₂ l₁ l₂, CountPrime Q e o q₁ ∧ CountPrime Q e o q₂ ∧ ¬ SameRow Q q₁ q₂ ∧
            ¬ CountDvd Q e o q₁ h ∧ ¬ CountDvd Q e o q₂ h ∧
            CountDvd Q e o q₁ m₁ ∧ CountDvd Q e o q₂ m₁ ∧
            am_mul Q e o q₁ q₁ l₁ ∧ am_mul Q e o q₂ q₂ l₂ ∧
            ∀ c, rc_count Q e o c → ¬ SameRow Q c o →
              Within Q e o b₁ c → CongruentCount Q e o m₁ c a₁ →
              Within Q e o l₁ c ∧ Within Q e o l₂ c ∧ BVAt Q e o q₁ Y₀ c ∧
              (∀ Z₀, IntrinsicSum Q Y₀ Z₀ o → BVAt Q e o q₂ Z₀ c) ∧
              ∀ p, CountPrime Q e o p → Smaller Q e o c p →
                ¬ BVAt Q e o p Y₀ c ∧ ∀ Z₀, IntrinsicSum Q Y₀ Z₀ o → ¬ BVAt Q e o p Z₀ c) ∧
        (BOFades Q e o (BUCoeff Q e o A B h) j ↔
          ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
          ∃ b, rc_count Q e o b ∧ ∀ c, rc_count Q e o c → ¬ SameRow Q c o →
            Within Q e o b c → CongruentCount Q e o m₁ c a₁ → ∃ p a n v g x t s,
              BOrLoss Q e o A B h F G c p a n ∧ BKAt Q e o (BODiv Q e o G) n p v ∧
              BAmReading Q e o (BODiv Q e o G) d p r g ∧ am_mul Q e o g v x ∧
              am_mul Q e o k x t ∧ am_mul Q e o n n s ∧ Box Q e o t s) := by
  constructor
  · intro ind
    obtain ⟨C,F,x,y,z,pick,free,pt,ny,neg,pair⟩ :=
      (bor_direction w hA hB mask nh path ij).mp ind
    obtain ⟨k,hk,limits⟩ := bam_pair w pt ny neg pair
    obtain ⟨chain,list,sub⟩ := bv_forget w pick
    have fresh : BVFresh Q F x := fun a b member xa =>
      free.1 ((bu_closed w chain).2.2.1 a x (sub a b member) (am_rev xa))
    obtain ⟨a₁,m₁,b₁,ha,hm,nm,hb,hm₁,avoid⟩ :=
      bam_list w (bv_insert list ij pt fresh) ((bu_mask w hA hB).2 h mask).1 nh
    exact ⟨C,F,x,y,z,k,pick,free,pt,ny,neg,hk,limits,a₁,m₁,b₁,ha,hm,nm,hb,hm₁,avoid,
      bam_test w hA hB mask nh path list (bo_more path ij) hd cut ha hm nm tri⟩
  rintro ⟨C,F,x,y,z,k,pick,free,pt,_⟩
  exact ⟨_,bu_more (bv_forget w pick).1 ij ⟨y,pt⟩ free⟩

#print axioms bam_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
