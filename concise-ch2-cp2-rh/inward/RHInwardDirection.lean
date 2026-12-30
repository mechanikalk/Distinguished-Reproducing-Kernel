import RHInwardMotion
import RHInwardReflect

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
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- The references cannot collapse to a single direction. This uses
    a single answer of the perpendicular test and the blank diagram. -/
theorem inward_off (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (axis : ∀ x, Contact.A Q e x → PathAxis Q e x)
    (detect : ∀ k x t o, Q k t → Contact.A Q k x → (∀ i, ¬ Q o i) →
      PathMatch Q e k x k o → ∀ i, ¬ Q x i)
    (total : ∀ x, ∃ u, LocalStep Q e f x u) (ej : PathTurn Q f e e j) :
    ¬ ∀ x, Contact.A Q e x := by
  intro all
  obtain ⟨o,zero⟩ := incidence_blank loop axis total ej
  obtain ⟨r,step⟩ := total o
  obtain ⟨w,we,fw⟩ := inward_middle sym loop ff axis detect zero step
  obtain ⟨d,de,df,_⟩ := step
  have ef := ge_touch (frame_direction.mp (all f)) (sym _ _ de) (sym _ _ df)
  exact (spin_quiet sym).mp fw e (.inl ef) we

/-- A point in every direction is blank, so forward inclusion of
    direction memberships already carries blanks to blanks. -/
theorem inward_zero (axis : ∀ x, Contact.A Q e x → PathAxis Q e x)
    (off : ¬ ∀ x, Contact.A Q e x)
    (keep : ∀ k, Contact.A Q k x → Contact.A Q k u) (z : Origin Q x) :
    Origin Q u := by
  have all (k : X) := keep k (.inr (fun ⟨t,_,xt⟩ => z t xt))
  rcases incidence_reach axis (all e) with zero|⟨_,_,p,h⟩
  · exact zero
  exact (off (fun k => local_incidence ((p.1.2.2 h k).mpr (all k)))).elim

/-- The forward part of a motion is enough. For either slot, its
    output names after row completion are exactly the computed paths.
    Each completed slot covers all names and each original pair
    preserves and reflects every contact. -/
theorem inward_motion (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (reach : ∀ x, Contact.A Q e x → ReachesUnit Q e x)
    (off : ¬ ∀ x, Contact.A Q e x)
    (left : ∀ x, ∃ u, H x u) (right : ∀ x, ∃ u, G x u)
    (first : ∀ x u k, H x u → Contact.A Q k x → Contact.A Q k u)
    (second : ∀ x u k, G x u → Contact.A Q k x → Contact.A Q k u)
    (send : ∀ x y u v, H x u → G y v → Q x y → Q u v) :
    ∃ a b, H e a ∧ G e b ∧ PathReturn Q e a b ∧
    (∀ x y, ContactPath Q e a x y ↔ ∃ u, H x u ∧ Contact.Row Q u y) ∧
    (∀ x y, ContactPath Q e b x y ↔ ∃ u, G x u ∧ Contact.Row Q u y) ∧
    (∀ x y u v, H x u → G y v → (Q x y ↔ Q u v)) := by
  have axis := (inward_axis sym loop).mp reach
  obtain ⟨a,ea⟩ := left e
  obtain ⟨b,eb⟩ := right e
  have p : Transmits Q H G :=
    ⟨left,right,fun h => ⟨fun k => first _ _ k h,
      inward_zero axis off (fun k => first _ _ k h)⟩,
      fun h => ⟨fun k => second _ _ k h,inward_zero axis off (fun k => second _ _ k h)⟩,
      fun h k => send _ _ _ _ h k⟩
  exact ⟨a,b,ea,eb,inward_complete sym loop reach p ea eb⟩

#print axioms inward_off
#print axioms inward_zero
#print axioms inward_motion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
