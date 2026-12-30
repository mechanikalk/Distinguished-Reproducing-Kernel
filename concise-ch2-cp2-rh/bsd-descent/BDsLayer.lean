import BDsFar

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

/-- The two initial-segment questions at adjacent depths. Every mask
    may detect the linear bound, with the conclusion at the original mask. -/
def BDsLayer (Q : X → X → Prop) (e o A B h i j : X) : Prop :=
  (BUIndependent Q e o A B j → BUIndependent Q e o A B i) ∧
  (BOFades Q e o (BUCoeff Q e o A B h) j →
    ∀ t g G, rc_count Q e o t → ¬ SameRow Q t o → am_mul Q e o t h g →
      BORepeat Q e o (BUCoeff Q e o A B g) i G →
        BDsFar Q e o G ∧ (BDsSide Q e o G → BOFades Q e o (BUCoeff Q e o A B h) i)) ∧
  (BOFades Q e o (BUCoeff Q e o A B h) j →
    ¬ BOFades Q e o (BUCoeff Q e o A B h) i → ¬ BUClaim Q e o A B h)

theorem bds_layer (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hi : rc_count Q e o i) (ij : IntrinsicSum Q i e j) : BDsLayer Q e o A B h i j := by
  have earlier : BUIndependent Q e o A B j → BUIndependent Q e o A B i := by
    intro later
    obtain ⟨C,_,path,_,_⟩ := (bu_advance w hi ij).mp later
    exact ⟨C,path⟩
  refine ⟨earlier,?_,fun fade no claim => no ((claim i hi).mp
    (earlier ((claim j (rc_succ hi ij)).mpr fade)))⟩
  intro fade t g G ht nt th path
  obtain ⟨hh,⟨_,two,_,bh⟩,_⟩ := (bu_mask w hA hB).2 h mask
  have transfer := be_finite w hA hB (be_one w hA hB) two hh bh ht nt th
  have src := bu_data w (bu_law w hA hB (count_mul w ht hh th))
  have data := (bo_layer w src path).2
  have thin := (bo_replace w src src (fun x _ _ hx nx => src.2.2 x x _ _ hx nx am_refl)
    (bo_more path ij) am_refl).mp ((transfer j).mp fade)
  have swing := bds_swing w data thin
  exact ⟨bds_far w data swing,fun side =>
    (transfer i).mpr ⟨G,path,bds_down w data swing side⟩⟩

#print axioms BDsLayer
#print axioms bds_layer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
