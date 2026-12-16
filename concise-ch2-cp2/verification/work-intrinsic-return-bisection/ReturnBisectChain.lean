import ReturnBisectBase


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

/-- A family of subintervals of the unit interval. Every pair is nested
    and for each member the family also contains one of its halves. -/
def dy_chain (Q : X → X → Prop) (e o : X) (D : X → X → Prop) :=
  D o e ∧
  (∀ a b, D a b → NormTest Q e o a ∧ NormTest Q e a b ∧ NormTest Q e b e) ∧
  (∀ a b u v, D a b → D u v →
    (NormTest Q e a u ∧ NormTest Q e v b) ∨ (NormTest Q e u a ∧ NormTest Q e b v)) ∧
  ∀ a b, D a b → ∃ u v, D u v ∧ dy_step Q e a b u v

def dy_common (Q : X → X → Prop) (e : X) (D : X → X → Prop) (x : X) :=
  ∀ a b, D a b → dy_in Q e a b x

def dy_law (Q : X → X → Prop) (e o : X) :=
  ∀ D : X → X → Prop, dy_chain Q e o D →
    ∃ x, dy_common Q e D x ∧ ∀ y, dy_common Q e D y → y=x

def dy_table (K : X → X → X → Prop) (e : X) :=
  ∃ o, Origin (Links K) o ∧ dy_law (Links K) e o

#print axioms dy_chain
#print axioms dy_common
#print axioms dy_law
#print axioms dy_table
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
