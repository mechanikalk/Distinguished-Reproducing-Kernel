import BinaryReturnBase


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

/-- One column as seen by all paired motions of the incidence relation. -/
def br_entry (Q : X → X → Prop) (e f o x y b : X) :=
  ∃ a M, Radial Q e a ∧ rl_seen Q x y a e ∧ Slide Q f M ∧ M o e ∧ M a b

def br_projection (Q : X → X → Prop) (e f o x y u v : X) :=
  ∃ a b c, ShiftEntry Q e f o x y a ∧ ShiftEntry Q e f o y y b ∧
    Radial Q e u ∧ Radial Q e v ∧ PointScale Q e o a u c ∧ PointScale Q e o b v c

def br_trip (Q : X → X → Prop) (e f o x y u z : X) :=
  ∃ v, br_projection Q e f o x y u v ∧ br_projection Q e f o y x v z

def br_stop (Q : X → X → Prop) (e f o t : X) :=
  ∃ u F x, Inspect Q (ProbeSymmetry Q) (br_trip Q e f o) e o t F x u ∧
    Finished Q F ∧ SameRow Q u e

def br_axis (Q : X → X → Prop) (e x : X) :=
  ∃ a, Radial Q e a ∧ SameProbes Q x e a e

/-- A ternary output computed directly from a binary relation.
    Neither a label table nor its automorphisms occur in the input. -/
def br_table (Q : X → X → Prop) (e f o x y z : X) :=
  br_axis Q e x ∧ br_axis Q e y ∧
    ∃ h t b, br_entry Q e f o e e h ∧ br_stop Q e f o t ∧
      br_entry Q e f o x y b ∧ PencilTrack Q e f o b h z t

def br_change (Q : X → X → Prop) :=
  ∃ D x y z, ProbeSymmetry Q D ∧ D x y ∧ Q x z ∧ ¬ Q y z

#print axioms br_entry
#print axioms br_projection
#print axioms br_trip
#print axioms br_stop
#print axioms br_axis
#print axioms br_table
#print axioms br_change
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
