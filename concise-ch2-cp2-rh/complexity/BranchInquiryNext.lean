import BranchInquiryRecords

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

/-- A count can hold the successor precisely when it
    strictly exceeds the preceding count. -/
theorem branch_inquiry_next (w : rw_marked Q e o f M D P) :

    ∀ a b c, rc_count Q e o a → IntrinsicSum Q a e b → rc_count Q e o c →
      (¬ ro_less Q e o c b ↔ ro_less Q e o a c) := by

  intro a b c ha step hc
  constructor
  · intro room
    rcases ro_total w (rc_self w ha) (rc_self w hc) with eq|lt|gt
    · exact (room (ro_lt_rows w (roc_next w step) eq am_refl)).elim
    · exact lt
    exact (room (ro_trans w gt (roc_next w step))).elim
  intro lt low
  rcases branch_cut_successor w ha step hc low with prev|same
  · exact ro_reverse w lt prev
  exact ro_strict w lt (am_rev same)

#print axioms branch_inquiry_next
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
