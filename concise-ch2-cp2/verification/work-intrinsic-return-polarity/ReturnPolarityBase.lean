import ReturnUniformMeter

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


/-- The additive opposite is a relation on names. Its value will
    be unique up to equality of incidence rows. -/
def po_neg (Q : X → X → Prop) (o x y : X) := IntrinsicSum Q x y o

/-- Reverse only the second argument by the intrinsic opposite. -/
def po_flip (Q : X → X → Prop) (o x y : X) :=
  ∃ z, po_neg Q o y z ∧ Q x z

/-- The conditions for changing polarity without changing the point
    names or losing the incidence information of a column. -/
def po_map (Q : X → X → Prop) (o : X) :=
  sc_pair Q (po_neg Q o) (po_neg Q o) ∧
    ∀ {x y}, po_neg Q o x y → po_neg Q o y x

#print axioms po_neg
#print axioms po_flip
#print axioms po_map
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
