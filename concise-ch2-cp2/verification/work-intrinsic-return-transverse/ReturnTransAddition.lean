import ReturnTransEarly
import ReturnTransOrder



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


/-- The displacement in the hypothesis is addition of the recovered
    unit on every point. The equality is up to incidence rows. -/
theorem tr_add (g : tr_chart Q e o M) (x y : X) :
    IntrinsicSum Q e x y ↔ ∃ z, M x z ∧ SameRow Q z y :=
  tr_early_add (tr_weaken g) x y

/-- Every radial input has a unique output. Here actual point equality
    is recovered, even when the ambient language allows duplicate names. -/
theorem tr_increment (g : tr_chart Q e o M) (st : Start Q e f o)
    (rx : Radial Q e x) (y : X) : M x y ↔ Plus Q e f e x y :=
  tr_early_increment (tr_weaken g) (sx_table st).spine rx y

/-- No point stays fixed, even up to indistinguishable rows. -/
theorem tr_no_fixed (g : tr_chart Q e o M) (xy : M x y) : ¬ SameRow Q x y :=
  tr_early_free (tr_weaken g) xy

theorem tr_independent (g : tr_chart Q e o M) (h : tr_chart Q e o N)
    (xy : M x y) (xz : N x z) : SameRow Q y z :=
  tr_early_same (tr_weaken g) (tr_weaken h) xy xz

#print axioms tr_add
#print axioms tr_increment
#print axioms tr_no_fixed
#print axioms tr_independent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
