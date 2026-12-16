import ReturnShiftSum
import ReturnShiftForce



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


variable {L A B : X → X → X → Prop}

/-- The same forward shift on the other incidence table is the
    opposite shift on the compact table. Neither operation takes a sign. -/
theorem sh_change (du : Partners K L e f o) (yb : IntrinsicSum (Links K) y b o) :
    sh_keep (Links L) x y a ↔ sh_keep (Links K) x b a := by
  have p := (datum_returns_at du.1).spine
  have neg := negate_bridge p
  constructor
  · intro h i j xi bj
    obtain ⟨v,vi⟩ := neg.right i
    obtain ⟨w,wj⟩ := neg.right j
    have yw := push_sum neg (negate_reverse p yb) (negate_reverse p vi) (negate_reverse p wj) bj
    exact (sh_col du wj a).mp (h v w ((sh_col du vi x).mpr xi) ((sh_sum du y v w).mpr yw))
  intro h v w xv yw
  obtain ⟨i,vi⟩ := neg.left v
  obtain ⟨j,wj⟩ := neg.left w
  have bj := push_sum neg yb vi wj ((sh_sum du y v w).mp yw)
  exact (sh_col du wj a).mpr (h i j ((sh_col du vi x).mp xv) bj)

theorem sh_back (du : Partners K L e f o) (nx : x≠o) :
    sh_keep (Links L) x y a ↔ RowChart (Links K) e f o x y a := by
  have r := datum_returns_at du.1
  have p := r.spine
  obtain ⟨b,yb⟩ := (negate_bridge p).left y
  refine (sh_change du yb).trans ((sh_force r nx).trans ?_)
  exact ⟨fun h => chart_undo p h (negate_reverse p yb),fun h => chart_undo p h yb⟩

theorem sh_back_of (du : Partners K L e f o) (h : RowChart (Links K) e f o x y a) :
    sh_keep (Links L) x y a := by
  have p := (datum_returns_at du.1).spine
  obtain ⟨b,yb⟩ := (negate_bridge p).left y
  exact (sh_change du yb).mpr (sh_shift p (chart_undo p h yb))

#print axioms sh_change
#print axioms sh_back
#print axioms sh_back_of
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
