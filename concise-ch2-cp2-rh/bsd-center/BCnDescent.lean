import BCnForward
import BCnBackward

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

/-- At a successful next pass, the earlier test is equivalent to
    cancellation of its signed reciprocal means. -/
theorem bcn_descent (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (next : BOThin Q e o (BODiv Q e o G)) :
    BOThin Q e o G ↔ BCnAverage Q e o G :=
  ⟨fun thin => bcn_forward w data thin (bcn_adjacent w data thin next),
    bcn_backward w data⟩

/-- Hold the original layer fixed while varying the summands used
    to read it. -/
def BCnAt (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (i : X)
    (G : X → X → Prop) : Prop :=
  (BOFades Q e o F i ↔ BCnAverage Q e o G) ∧
  (BOFades Q e o F i → BCnZero Q e o G)

theorem bcn_read (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (here : BOFades Q e o G o ↔ BOFades Q e o F i)
    (next : BOFades Q e o G e) : BCnAt Q e o F i G := by
  have same : BOAgree Q e o G G := fun n _ _ hn nn => data.2.2 n n _ _ hn nn am_refl
  have step := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have pass := (bo_replace w data data same (bo_more (bo_begin am_refl) step) am_refl).mp next
  have now := here.symm.trans (bo_replace w data data same (bo_begin am_refl) am_refl)
  exact ⟨now.trans (bcn_descent w data pass),fun fade => bcn_adjacent w data (now.mp fade) pass⟩

#print axioms bcn_descent
#print axioms BCnAt
#print axioms bcn_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
