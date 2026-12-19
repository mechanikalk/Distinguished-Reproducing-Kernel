import HBLive

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ρ : α → X}
variable {N U V W B C D₁ E Y Z T L A₀ A₁ X₀ X₁ : (X × (α → X)) × (X × (α → X))}
variable {A A' B' : X × (α → X)}
variable {D₀ E₀ : X → X → Prop}
variable {S : X → Prop} {G : (X → X → Prop) → X → Prop}

variable {T₁ T₂ T₃ : X → X → X → Prop}
variable {J₀ : X → X → Prop}

/-- Conclusions for the actual observers on a fixed graph. -/
def HBAction (Q : X → X → Prop) (e o : X) {α : Type} (I : α → Prop)
    (F : (α → X → Prop) → X → Prop) (R : (α → X) → (α → X) → Prop)
    (N : (X × (α → X)) × (X × (α → X))) (h : X) : Prop :=
  (∀ x, Aligned Q e x → ∃ B, HBLine Q e o F R N h B x) ∧
  (∀ B x, HTPair Q e o F B N x →
    ((HBLine Q e o F R N h B x ∧ ¬ SameRow Q x o) ↔
      ∃ C, HMEigen Q e o F R (HMCore Q e o F R N) h B C)) ∧
  ∀ B x, HBLine Q e o F R N h B x →
    (∀ C y, HBLine Q e o F R N h C y → SameRow Q x y → HKSame Q e o I B C) ∧
    (∃ C, HOAction Q e o F R B C) ∧
    ∀ C, HOAction Q e o F R B C →
      (∀ Y, HMCore Q e o F R N Y → HMRead Q e o F h B C Y) ∧
      ∃ y, am_mul Q e o h x y ∧ HBLine Q e o F R N h C y

theorem hb_action (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (total : ∀ U, HOSpace Q e o F R U → ∃ V, HOAction Q e o F R U V) (seed : HOSpace Q e o F R N)
    (ev : HMEigen Q e o F R (HMCore Q e o F R N) h U V) :
    HBAction Q e o I F R N h := by
  exact ⟨fun _ rx => ha_find w idx seed ev rx,
    fun _ _ bn => hb_eigen w idx total seed ev bn,
    fun _ _ line => ⟨fun _ _ other => hb_unique w idx seed ev line other,
      total _ line.1.1,fun _ => hb_step w idx total seed line⟩⟩

#print axioms HBAction
#print axioms hb_action
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
