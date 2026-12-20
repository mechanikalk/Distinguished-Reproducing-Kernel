import BranchInquiryRange

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- Each recovered width has a predecessor, including
    width one at depth zero. -/
theorem branch_inquiry_predecessor (w : rw_marked Q e o f M D P) :

    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∃ p, rc_count Q e o p ∧ IntrinsicSum Q p e d := by

  intro t n d two power
  obtain ⟨hd,live,_⟩ := branch_count w two power
  exact (rc_cases hd).resolve_left live

#print axioms branch_inquiry_predecessor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
