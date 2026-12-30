import BYwSupport
import BYwSigns
import BYwCross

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Each clause concerns the one reading G. The first two tail
    bounds use no hypothesis on the size of the signed total. -/
def BYwCore (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      BYqTail Q e o G ∧
      (∀ t, rc_count Q e o t → ¬ SameRow Q t o →
        BYqTail Q e o (BSpRough Q e o t G) ∧
        (BYqBoth Q e o (BSpRough Q e o t G) ↔
          ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ BSpRed Q e o G p)) ∧
      ((∃ d x, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ G d x ∧ Smaller Q e o x o) ↔
        BYqBoth Q e o G) ∧
      (BYwAll Q e o G ↔ BXqSupply Q e o (BUCoeff Q e o A B h)) ∧
      (∀ j, BOFades Q e o G j → BYwCross Q e o G ∧ BYqBoth Q e o G ∧ BYwAll Q e o G ∧
        ∀ t, rc_count Q e o t → ¬ SameRow Q t o → BYwCross Q e o (BSpRough Q e o t G)) ∧
      (BOFades Q e o (BUCoeff Q e o A B h) i → BYqPay Q e o G ∧
        ∀ t, rc_count Q e o t → ¬ SameRow Q t o → BYqPay Q e o (BSpRough Q e o t G)) ∧
      ∀ p b, CountPrime Q e o p → IntrinsicSum Q e e b →
        (BSpRed Q e o (BUCoeff Q e o A B h) p ↔ BSpRed Q e o G p) ∧
        (BSpRed Q e o G p ↔ BYwRed Q e o b p G)

theorem byw_core (w : rw_marked Q e o f M D P) : BYwCore Q e o := by
  intro A B h hA hB mask nh i G path
  have src := (bu_reading w hA hB mask).1
  have data := (bo_layer w src path).2
  have tail := (byw_tail w hA hB mask nh path (count_one w) (am_one_live w)).1
  have rough := fun t ht nt => (byw_tail (t := t) w hA hB mask nh path ht nt).2
  have support := fun t => byw_support (t := t) w hA hB mask path rough
  have test := byw_loss w hA hB mask path rough
  refine ⟨tail,fun t ht nt => ⟨rough t ht nt,(support t ht nt).1⟩,test,
    byw_all w hA hB mask path (fun t ht nt => (support t ht nt).1),?_,?_,
    fun _ _ hp two => byw_fixed w hA hB mask hp two path⟩
  · intro j fade
    have full := byw_cross w data tail fade
    have cuts := fun t ht nt => byw_cross w (bsp_rough_data w data ht nt) (rough t ht nt)
      (bsp_layer w hA hB mask path fade ht nt)
    exact ⟨full,test.mp (byw_cross_hit w data full),
      fun t ht nt => (support t ht nt).2.mp (byw_cross_hit w (bsp_rough_data w data ht nt)
        (cuts t ht nt)),cuts⟩
  intro fade
  have thin := (bo_replace w src src
    (fun x _ _ hx nx => src.2.2 x x _ _ hx nx am_refl) path am_refl).mp fade
  refine ⟨byq_pay w tail thin,?_⟩
  intro t ht nt
  have out := bsp_rough_data w data ht nt
  have same : BOAgree Q e o (BSpRough Q e o t G) (BSpRough Q e o t G) := fun n _ _ hn nn => out.2.2 n n _ _ hn nn am_refl
  have reduced := bsp_layer w hA hB mask path
    (show BOFades Q e o G o from ⟨G,bo_begin am_refl,thin⟩) ht nt
  exact byq_pay w (rough t ht nt)
    ((bo_replace w out out same (bo_begin (n := o) am_refl) am_refl).mp reduced)

#print axioms BYwCore
#print axioms byw_core
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
