import BUlAxis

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

/-- Keep the same finite exclusions throughout. The first clause
    applies at a thin layer. The second needs no thin layer. -/
def BUlCommon (Q : X → X → Prop) (e o A B h : X) (U' : X → Prop) : Prop :=
  ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
    (∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      BOFades Q e o (BUCoeff Q e o A B h) i →
      ∃ p k d y, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p h ∧
        rpow_at Q e o p k d ∧ ¬ SameRow Q k o ∧ G d y ∧ Smaller Q e o y o ∧
        U' p ∧ BUlBand Q e o A B h i d) ∧
    (SameRow Q A o ∨ SameRow Q B o →
      ∀ r J, IntrinsicSum Q e e r → rc_count Q e o J → Within Q e o r J →
        ∃ p d, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p h ∧
          U' p ∧ am_mul Q e o p p d ∧ BUlBand Q e o A B h J d ∧
          ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G → Within Q e o i J →
            ∃ y, G d y ∧ Smaller Q e o y o)

theorem bul_common (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) {U' : X → Prop} (good : BVOutside Q e o U') :
    BUlCommon Q e o A B h U' := by
  intro t ht nt
  refine ⟨?_,fun axis _ _ two hJ rJ => bul_axis w hA hB mask nh axis two hJ rJ good ht nt⟩
  intro i G path fades
  have data := (bu_reading w hA hB mask).1
  have thin := (bo_replace w data data
    (fun n _ _ hn nn => data.2.2 n n _ _ hn nn am_refl) path am_refl).mp fades
  exact bul_thin w hA hB mask nh path thin good ht nt

/-- Use the actual two grids of an insertion. Their positions are fixed
    before either the depth tested for cancellation or its prime. -/
theorem bul_face (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (pair : BQtPair Q e o A B h q i j C F x y) :
    ∃ R S l k, BCuCorners Q e o A B i C F R ∧
      BCuCorners Q e o A B j (BUSpan Q e o A B C x) (BVInsert Q F x y) S ∧
      rpow_at Q e o q i l ∧ rpow_at Q e o q j k ∧
      ∀ G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
        BUlCommon Q e o A B h (BQtFace Q e o A B h j l k x C F G R S) := by
  obtain ⟨R,S,l,k,_,_,_,_,old,new,left,right,all⟩ := pair
  exact ⟨R,S,l,k,old,new,left,right,fun G path =>
    bul_common w hA hB mask nh (all G path).2.1⟩

#print axioms BUlCommon
#print axioms bul_common
#print axioms bul_face
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
