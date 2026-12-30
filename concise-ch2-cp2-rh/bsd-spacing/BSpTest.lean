import BSpSame
import BSpSmall
import BSpTail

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

/-- Every later depth is tested on this very layer. In the negative
    direction even the sign of the original unit is included. -/
def BSpTest (Q : X → X → Prop) (e o A B h i : X) (G : X → X → Prop) : Prop :=
  BBFactors Q e o G ∧
  (∀ n l t v z, rc_count Q e o n → rc_count Q e o l → BACovers Q e o n l →
    BKAt Q e o (BAOnes Q e) n e t → BOTotal Q e o (BODiv Q e o G) n v →
    am_mul Q e o l v z → BSpMix Q e o G n l n t z) ∧
  (BSpSmall Q e o G → ∀ k, IntrinsicSum Q i e k → BOFades Q e o (BUCoeff Q e o A B h) k) ∧
  (BUIndependent Q e o A B i →
    ∃ C H, BVPick Q e o A B i C H ∧ BSpMarked Q e o A B h i H G) ∧
  ∀ j k, rc_count Q e o j → ¬ SameRow Q j o → IntrinsicSum Q i j k →
    BOFades Q e o (BUCoeff Q e o A B h) k → ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
      BOFades Q e o (BSpRough Q e o t G) j ∧ BATail Q e o (BSpRough Q e o t G) ∧
      (∀ m, rc_count Q e o m → ¬ SameRow Q m o → BSpLow Q e o (BSpRough Q e o t G) m) ∧
      (¬ SameRow Q j e → BSpNegative Q e o (BSpRough Q e o t G)) ∧
      ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧
        BSpSame Q e o (BUCoeff Q e o A B h) i p

theorem bsp_test (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BSpTest Q e o A B h i G := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have src := bu_data w (bu_law w hA hB hh)
  have data := (bo_layer w src path).2
  have one := bk_unit w (bu_start am_refl am_refl) path
  refine ⟨bsp_factor w hA hB hh path,fun _ _ _ _ _ => bsp_abel w data,
    fun small _ step => ⟨_,bo_more path step,bsp_sufficient w data small⟩,
    bsp_pick w hA hB mask nh path,?_⟩
  intro j k hj nj ij fade t ht nt
  have later := (bsp_split w src path hj ij).mp fade
  have test := bsp_layer w hA hB mask path later ht nt
  have out := bsp_rough_data w data ht nt
  have unit := bsp_rough_one w ht nt one
  exact ⟨test,bsp_tail w hA hB mask path nj later ht nt,
    fun _ => bsp_low w out unit nj test,fun ne => bsp_deeper w out unit nj ne test,
    bsp_witness w hA hB mask path nj later ht nt⟩

#print axioms BSpTest
#print axioms bsp_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
