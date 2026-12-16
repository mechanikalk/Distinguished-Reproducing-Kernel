import RowAreaResults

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

/-- A candidate acts on every pair of names, has each blank row as
    neutral element and respects comparison in every live direction. -/
def ts_sum (Q : X → X → Prop) (x y z : X) :=
  let row (x y : X) := ∀ t, Q x t ↔ Q y t
  let blank (x : X) := ∀ t, ¬ Q x t
  let along (x y : X) := row x y ∨ ¬ ∃ z, Q x z ∧ Q y z
  let same (k x y : X) := ∀ t, along k t → (Q x t ↔ Q y t)
  ∃ T : X → X → X → Prop,
    (∀ a b, ∃ c, T a b c) ∧
    (∀ o, blank o → ∀ a, T o a a ∧ T a o a) ∧
    (∀ k a b c d i j, ¬ blank k → same k a b → same k c d → T a c i → T b d j → same k i j) ∧
    T x y z

theorem ts_iff (w : rw_marked Q e o f M D P) :
    ts_sum Q x y z ↔ IntrinsicSum Q x y z := by
  constructor
  · rintro ⟨T,all,zero,carry,hit⟩
    refine ⟨T,⟨all,fun ho => zero _ ho,?_⟩,hit⟩
    intro k a b c d i j nk ab cd ac bd
    exact (rw_same w.1).mp (carry k a b c d i j nk
      ((rw_same w.1).mpr ab) ((rw_same w.1).mpr cd) ac bd)
  rintro ⟨T,s,hit⟩
  refine ⟨T,s.total,fun _ ho => s.zero ho,?_,hit⟩
  intro k a b c d i j nk ab cd ac bd
  exact (rw_same w.1).mpr (s.compatible nk ((rw_same w.1).mp ab) ((rw_same w.1).mp cd) ac bd)

#print axioms ts_sum
#print axioms ts_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
