import BCnDescent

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

/-- Each fixed selection of exponents with nonzero coefficient
    recovers the same earlier test. -/
def BCnLayer (Q : X → X → Prop) (e o : X) (F G : X → X → Prop) (i : X) : Prop :=
  BCnAt Q e o F i G ∧ ∀ d t a, rc_count Q e o d → ¬ SameRow Q d o →
    rc_count Q e o t → ¬ SameRow Q t o → CountDvd Q e o d t → G d a → ¬ SameRow Q a o →
    BCnAt Q e o F i (BSlSlice Q e o d t G)

theorem bcn_layer (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ij : IntrinsicSum Q i e j) (fade : BOFades Q e o (BUCoeff Q e o A B h) j) :
    BCnLayer Q e o (BUCoeff Q e o A B h) G i := by
  have src := bu_data w (bu_law w hA hB ((bu_mask w hA hB).2 h mask).1)
  have data := (bo_layer w src path).2
  have here : BOFades Q e o G o ↔ BOFades Q e o (BUCoeff Q e o A B h) i :=
    (bsp_split w src path (rc_null am_refl) ((rc_add_zero w am_refl).mpr am_refl)).symm
  have next := (bsp_split w src path (count_one w) ij).mp fade
  refine ⟨bcn_read w data here next,?_⟩
  intro d t a hd nd ht nt dt da na
  exact bcn_read w (bsl_data w data hd nd ht nt)
    ((bsl_test w hA hB mask path hd nd ht nt dt da na (rc_null am_refl)).trans here)
    ((bsl_test w hA hB mask path hd nd ht nt dt da na (count_one w)).mpr next)

#print axioms BCnLayer
#print axioms bcn_layer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
