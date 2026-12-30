import BLongTail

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

/-- Two successive signed square tests are exactly the signed
    reciprocal mean test on the earlier layer and the short
    spacings of that layer. The long spacings then vanish separately. -/
theorem blong_pair (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j) :
    (BOFades Q e o (BUCoeff Q e o A B h) i ∧ BOFades Q e o (BUCoeff Q e o A B h) j) ↔
      BCnAverage Q e o G ∧ BLongShort Q e o G := by
  have src := (bu_reading w hA hB mask).1
  have same : BOAgree Q e o (BUCoeff Q e o A B h) (BUCoeff Q e o A B h) :=
    fun n _ _ hn nn => src.2.2 n n _ _ hn nn am_refl
  have data := (bo_layer w src path).2
  have next := bo_more path ij
  have here := bo_replace w src src same path am_refl
  have later := bo_replace w src src same next am_refl
  have square := bwn_square w src next
    (bwn_chord w (bo_repeat_data w data) (bwn_shift w hA hB mask nh next))
  have tail := blong_tail w data (bmag_small w hA hB mask nh path)
  constructor
  · rintro ⟨first,second⟩
    have avg := (bcn_descent w data (later.mp second)).mp (here.mp first)
    exact ⟨avg,(blong_square w data (tail avg)).mp (square.mp second)⟩
  rintro ⟨avg,short⟩
  exact ⟨here.mpr (bcn_backward w data avg),
    square.mpr ((blong_square w data (tail avg)).mpr short)⟩

#print axioms blong_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
