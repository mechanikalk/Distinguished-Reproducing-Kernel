import BObHead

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

/-- Use the given depth of the original equation in the growth test. -/
theorem bob_fades (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BOFades Q e o (BUCoeff Q e o A B h) i ↔ BObSmall Q e o G := by
  have src := (bu_reading w hA hB mask).1
  have refl : BOAgree Q e o (BUCoeff Q e o A B h) (BUCoeff Q e o A B h) :=
    fun x _ _ hx nx => src.2.2 x x _ _ hx nx am_refl
  exact (bo_replace w src src refl path am_refl).trans (bob_small w hA hB mask nh path)

/-- The unresolved assertion compares the length selected by the
    second difference to growth of that very sequence of differences.
    Both witnesses in the reverse direction already exist. -/
theorem bob_claim (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (two : IntrinsicSum Q e e r) (prime : CountPrime Q e o r) (hit : CountDvd Q e o r h) :
    BUClaim Q e o A B h ↔
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      ∀ c z, BObEdge Q e o G r c z →
        ((∃ j C y, BUChain Q e o A B j C ∧ IntrinsicSum Q r j y ∧ am_mul Q e o c y z) ↔
          BObSmall Q e o G) := by
  have src := (bu_reading w hA hB mask).1
  constructor
  · intro claim i G path c z edge
    exact (bob_rank w hA hB mask path two prime hit edge).symm.trans
      ((claim i (bo_layer w src path).1).trans (bob_fades w hA hB mask nh path))
  intro link i hi
  obtain ⟨G,path⟩ := (bu_reading w hA hB mask).2.2.1 i hi
  obtain ⟨c,z,edge⟩ := bob_supply w (bo_layer w src path).2 prime.1 prime.2.1
  exact (bob_rank w hA hB mask path two prime hit edge).trans
    ((link i G path c z edge).trans (bob_fades w hA hB mask nh path).symm)

#print axioms bob_fades
#print axioms bob_claim
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
