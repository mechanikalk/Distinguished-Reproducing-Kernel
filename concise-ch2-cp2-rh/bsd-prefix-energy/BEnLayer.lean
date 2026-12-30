import BEnSmall
import BEnRelative
import BEnAdjacent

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
variable {E₀ : X → Prop}

/-- Use the existing two depths of F throughout, even when the row G
    has been restricted away from a fixed collection of primes. -/
def BEnAtDepth (Q : X → X → Prop) (e o : X) (F G : X → X → Prop) (i j : X) : Prop :=
  (∀ n l, rc_count Q e o n → BACovers Q e o n l →
    ∃ v h g, BEnRead Q e o G n l v h g ∧ rc_count Q e o h ∧ rc_count Q e o g ∧
      ∀ x y z, BEnRead Q e o G n l x y z → SameRow Q v x ∧ SameRow Q h y ∧ SameRow Q g z) ∧
  (BOFades Q e o F j → BEnRelative Q e o G) ∧
  (BOFades Q e o F i → BOFades Q e o F j → BEnAdjacent Q e o G) ∧
  (BEnSmall Q e o G → BOFades Q e o F i ∧ BOFades Q e o F j)

theorem ben_at (w : rw_marked Q e o f M D P) (data : BOData Q e o G) (unit : G e e)
    (here : BOFades Q e o F i ↔ BOThin Q e o G)
    (next : BOFades Q e o F j ↔ BOThin Q e o (BODiv Q e o G))
    (rel : BOFades Q e o F j → BHsRelative Q e o G) : BEnAtDepth Q e o F G i j := by
  refine ⟨?_,fun fade => ben_relative w data unit (rel fade),?_,?_⟩
  · intro n l hn cover
    obtain ⟨v,h,g,read,hh,hg⟩ := ben_read w data hn cover
    exact ⟨v,h,g,read,hh,hg,fun _ _ _ => ben_same w data read⟩
  · intro now after
    have thin := here.mp now
    exact ben_adjacent w data (bcn_forward w data thin (bcn_adjacent w data thin (next.mp after)))
  intro small
  obtain ⟨_,joint,down⟩ := bpz_joint w data
  have avg := ben_small w data small
  exact ⟨here.mpr (down avg),next.mpr (joint.mp avg).1⟩

/-- Every fixed finite omission gives tests on the very same depths
    of the original equation. -/
theorem ben_layer (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    BEnAtDepth Q e o (BUCoeff Q e o A B h) G i j ∧
    BEnAtDepth Q e o (BUCoeff Q e o A B h) (BSpRough Q e o t G) i j := by
  have src := (bu_reading w hA hB mask).1
  have data := (bo_layer w src path).2
  have one := bk_unit w (bu_start am_refl am_refl) path
  have out := bsp_rough_data w data ht nt
  have step : IntrinsicSum Q o e e := an_swap w ((rc_add_zero w am_refl).mpr am_refl)
  have start : BORepeat Q e o (BSpRough Q e o t G) o (BSpRough Q e o t G) :=
    bo_begin am_refl
  have here := (bsp_split w src path (rc_null am_refl) ((rc_add_zero w am_refl).mpr
    (show SameRow Q i i from am_refl))).trans (bsl_layer w hA hB mask path ht nt).symm
  have next := (bsp_split w src path (count_one w) ij).trans (bsl_layer w hA hB mask path ht nt).symm
  exact ⟨ben_at w data one (bfs_thin w src path) (bfs_thin w src (bo_more path ij))
      (fun fade => (bhs_layer w hA hB mask nh path ij fade ht nt).1),
    ben_at w out (bsp_rough_one w ht nt one) (here.trans (bfs_thin w out start))
      (next.trans (bfs_thin w out (bo_more start step)))
      (fun fade => (bhs_layer w hA hB mask nh path ij fade ht nt).2)⟩

#print axioms BEnAtDepth
#print axioms ben_at
#print axioms ben_layer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
