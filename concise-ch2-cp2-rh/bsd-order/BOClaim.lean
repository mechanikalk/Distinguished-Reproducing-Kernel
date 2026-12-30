import BOReading
import BOEscape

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X}

/-- Rank form of BSD for a member. At every depth ask whether
    independence and vanishing hold to at least that depth.
    This is a proposition to prove, never an input to bo_return. -/
def BOClaim (Q : X → X → Prop) (e o q a d c A J : X) : Prop :=
  ∀ s, rc_count Q e o s →
    (BOIndependent Q e o q a d c A J s ↔ BOFades Q e o (BXProduct Q e o c) s)

/-- Use any single-valued integer reading that passes the one-prime
    update. No product or order predicate in this formulation. -/
def BORuleClaim (Q : X → X → Prop) (e o q a d c A J : X) : Prop :=
  ∀ F, BOData Q e o F → BXRule Q e o c F →
    ∀ s G, BORepeat Q e o F s G →
      (BOIndependent Q e o q a d c A J s ↔ BOThin Q e o G)

theorem bo_present (w : rw_marked Q e o f M D P)
    (src : BXCoefficients Q e o c n q) (law : BOReading Q e o n q d c) :
    BOClaim Q e o q a d c A J ↔ BORuleClaim Q e o q a d c A J := by
  constructor
  · intro rank F data rule s G path
    exact (rank s (bo_layer w data path).1).trans (law.2.2.2.2 F data rule s s G am_refl path)
  intro all s hs
  obtain ⟨G,path⟩ := law.2.1 s hs
  exact (all _ law.1 src.1 s G path).trans (law.2.2.2.2 _ law.1 src.1 s s G am_refl path).symm

#print axioms BOClaim
#print axioms BORuleClaim
#print axioms bo_present
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
