import ReturnCompletionBase


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- Only the generated line is probed. Decidability here is a
    proposition at each generated point, with no membership function. -/
def lub_decided (Q : X → X → Prop) (e f o : X) :=
  ∀ U : X → Prop, (∀ x, U x → cb_constructible Q e f o x) →
    (∀ x, cb_constructible Q e f o x → U x ∨ ¬ U x) →
    (∃ x, U x) → (∃ b, lub_upper Q e f U b) →
    ∃ a, lub_upper Q e f U a ∧ ∀ b, lub_upper Q e f U b → NormBelow Q e f a b

theorem lub_decided_of (s : Start Q e f o) (c : lub_complete Q e f) :
    lub_decided Q e f o :=
  fun U inside _ => c U (fun _ u => cb_real s (inside _ u))

theorem lub_decide_le (h : rf_law Q e o) (s : Start Q e f o)
    (ax : Adjoint Q e f x x) (ay : Adjoint Q e f y y) :
    NormBelow Q e f x y ∨ ¬ NormBelow Q e f x y := by
  rcases lub_cases h s ay ax with l|l
  · exact .inr (lub_absurd s l)
  exact .inl l

#print axioms lub_decided
#print axioms lub_decided_of
#print axioms lub_decide_le
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
