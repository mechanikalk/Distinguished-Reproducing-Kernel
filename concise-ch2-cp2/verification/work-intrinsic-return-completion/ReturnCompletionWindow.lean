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

/-- Allow the unit as a limiting value even if it is never a radial
    reading. The order tests avoid equality on aliases. -/
def lub_cap (Q : X → X → Prop) (e o z : X) :=
  (∃ x, Projective.quadrance Q e true o x z) ∨ (NormTest Q e e z ∧ NormTest Q e z e)

/-- A test entirely in the projected comparisons. -/
def lub_window (Q : X → X → Prop) (e o : X) :=
  ∀ U : X → Prop, (∀ z, U z → ∃ x, Projective.quadrance Q e true o x z) →
    (∃ z, U z) → ∃ a, lub_cap Q e o a ∧ (∀ z, U z → NormTest Q e z a) ∧
      ∀ b, lub_cap Q e o b → (∀ z, U z → NormTest Q e z b) → NormTest Q e a b

/-- The test at the empty row of the incidence recovered from K. -/
def lub_table (K : X → X → X → Prop) (e : X) :=
  ∃ o, Origin (Links K) o ∧ lub_window (Links K) e o

#print axioms lub_cap
#print axioms lub_window
#print axioms lub_table
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
