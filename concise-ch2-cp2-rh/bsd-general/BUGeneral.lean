import BUClaim
import BUExample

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X}

/-- No regularity, rank, limit, group or choice of generators in the inputs.
    All observations are constructed also on the singular equations. -/
def BUGeneral (Q : X → X → Prop) (e o A B : X) : Prop :=
  (∃ h, BUMask Q e o A B h) ∧
  (∀ h, BUMask Q e o A B h →
    (∀ t, BUMask Q e o A B t → SameRow Q h t) ∧
    BUReading Q e o A B h ∧ (BUClaim Q e o A B h ↔ BUStep Q e o A B h)) ∧
  BUIndependent Q e o A B o ∧
  (∀ s C, BUChain Q e o A B s C →
    rc_count Q e o s ∧ BUClosed Q e o A B C ∧
    ∀ x, BULive Q e o A B x →
      (BUFree Q e o A B C x ↔ BUInterval Q e o A B C (BUSpan Q e o A B C x)) ∧
      (BUFree Q e o A B C x → ∀ t k, IntrinsicSum Q s e t → rc_count Q e o k →
        ∃ y, BUDrops Q e o A B C x k y ∧ BUSpan Q e o A B C x y ∧
          BUChain Q e o A B t (BUSpan Q e o A B C y))) ∧
  ∀ s t, rc_count Q e o s → IntrinsicSum Q s e t →
    (BUIndependent Q e o A B t ↔ BUAdvance Q e o A B s)

theorem bu_general (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) : BUGeneral Q e o A B := by
  have masks := bu_mask w hA hB
  refine ⟨masks.1,?_,⟨_,bu_begin am_refl⟩,?_,fun _ _ => bu_advance w⟩
  · intro h mask
    have reading := bu_reading w hA hB mask
    exact ⟨(masks.2 h mask).2.2,reading,bu_step w reading⟩
  intro s C path
  obtain ⟨hs,closed⟩ := bu_closed w path
  exact ⟨hs,closed,fun _ pt => ⟨bu_interval w closed pt,fun free _ _ st =>
    bu_fixed w path st pt free⟩⟩

/-- Both universal formulations express the same open problem.
    Each member uses its own independently constructed readings. -/
theorem bu_universal (w : rw_marked Q e o f M D P) :
    BUBSD Q e o ↔ ∀ A B, Whole Q e o A → Whole Q e o B →
      ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o → BUStep Q e o A B h := by
  constructor
  · exact fun claim A B hA hB h mask live =>
      (bu_step w (bu_reading w hA hB mask)).mp (claim A B hA hB h mask live)
  exact fun step A B hA hB h mask live =>
    (bu_step w (bu_reading w hA hB mask)).mpr (step A B hA hB h mask live)

#print axioms BUGeneral
#print axioms bu_general
#print axioms bu_universal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
