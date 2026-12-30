import BPoExact
import BPoWindow
import BPoFirst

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- Use every power of two observed as a denominator ratio within
    the chosen span. The same d selects the summands and the band.
    One threshold covers all these choices of d. -/
def BPoMoving (Q : X → X → Prop) (e o A B n x : X) (G : X → X → Prop) : Prop :=
  ∀ l c, rc_count Q e o l → ¬ SameRow Q l o → rc_count Q e o c →
    ∃ s, rc_count Q e o s ∧ ∀ m i d r t, rc_count Q e o m → ¬ SameRow Q m o →
      Within Q e o s m → rpow_at Q e o n i d → CountDvd Q e o d m →
      am_mul Q e o d d r → am_mul Q e o c r t → Within Q e o r m →
      Within Q e o m t → BPoRatio Q e o A B n x d → BPoWindow Q e o n G d l m

/-- A pole supplies every power of four in its own span. This is
    enough to recover the test from the selected moving slices. -/
theorem bpo_moving (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ni : ¬ SameRow Q i o) (pt : BPoFamily Q e o A B n n x) :
    BOFades Q e o (BUCoeff Q e o A B h) i ↔ BPoMoving Q e o A B n x G := by
  have one := bk_unit w (bu_start am_refl am_refl) path
  have atBase := bpo_sample w two prime hA hB mask nh path ⟨x,pt⟩ e n e
  have sample := fun p => atBase p (count_one w) (am_one_live w) prime.1 prime.2.1
    ⟨n,prime.1,am_one_left⟩ one (am_one_live w)
  obtain ⟨j,hj,nn⟩ := cd_mul w prime.1 prime.1
  have ne : ¬ SameRow Q j e := fun je => prime.2.2.1
    (factor_one w prime.1 prime.1 (am_move w nn am_refl am_refl je)).1
  have atFour := sample j hj (aq_live w nn prime.2.1 prime.2.1) ne
  constructor
  · intro fade l c hl nl hc
    obtain ⟨s,hs,all⟩ := atFour.mp fade l c hl nl hc
    refine ⟨s,hs,?_⟩
    intro m k d r t hm nm sm pow dm dd cr rm mt ratio
    obtain ⟨v,jv⟩ := (bpo_column w two prime nn hA hB pt pow).mp ratio
    exact (bpo_window w two prime hA hB mask path ni pow hm).mp
      (all m v d r t hm nm sm jv dm dd cr rm mt)
  intro moving
  apply atFour.mpr
  intro l c hl nl hc
  obtain ⟨s,hs,all⟩ := moving l c hl nl hc
  refine ⟨s,hs,?_⟩
  intro m k d r t hm nm sm pow dm dd cr rm mt
  obtain ⟨v,read⟩ := bpo_power w prime nn pow
  exact (bpo_window w two prime hA hB mask path ni read hm).mpr
    (all m v d r t hm nm sm read dm dd cr rm mt (bpo_ratio w two prime nn hA hB pt pow))

#print axioms BPoMoving
#print axioms bpo_moving
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
