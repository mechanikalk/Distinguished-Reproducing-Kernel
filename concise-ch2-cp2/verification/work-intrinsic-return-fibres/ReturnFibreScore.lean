import ReturnFibreOptimum
import ReturnFibreDescent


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

/-- An unimprovable score is below every score at the same endpoint.
    This follows from the metric, even for a partially ordered scalar cone. -/
theorem fr_minimum (r : ReturnsAt K e f o) (nx : x≠o)
    (best : fr_min K e f o x y) (h : fr_path K e f o x y d)
    (g : fr_path K e f o x z j) : NormBelow (Links K) e f d j := by
  obtain ⟨t,ot,_⟩ := fr_read r o x
  obtain ⟨u,oy,yx,uu⟩ := (fr_optimum r nx ot).mp best
  have p := r.spine
  have ru := (product_axes uu).1
  obtain ⟨k,dbl⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin ru ru
  have path : fr_path K e f o x y k := ⟨t,u,u,ot,oy,yx,uu,dbl⟩
  obtain rfl := fr_single r path h
  exact (fr_global r ot uu dbl (fr_interval r oy).1 g).1

theorem fr_keep (r : ReturnsAt K e f o) (best : fr_min K e f o x y)
    (h : fr_path K e f o x y d) (g : fr_path K e f o x z j)
    (le : NormBelow (Links K) e f j d) : fr_min K e f o x z := by
  obtain ⟨_,l,low⟩ := best
  obtain rfl := fr_single r l h
  obtain rfl := low z j g le
  exact ⟨_,g,low⟩

/-- Every old split has a no-worse successor outside any finite
    history. This clause alone says nothing about attainment. -/
def fr_progress (K : X → X → X → Prop) (e f o : X) :=
  ∀ x, x≠o → ∀ y d, fr_path K e f o x y d → ∀ S : X → Prop, Batch S →
    ∃ z j, fr_path K e f o x z j ∧ NormBelow (Links K) e f j d ∧
      ∀ u, S u → ¬ SameRow (Links K) z u

#print axioms fr_minimum
#print axioms fr_keep
#print axioms fr_progress
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
