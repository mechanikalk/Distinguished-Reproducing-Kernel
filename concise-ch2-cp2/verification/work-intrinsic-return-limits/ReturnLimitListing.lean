import ReturnLimitBase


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

open Concise.FieldModel.Ordered

/-- The previously constructed tower supplies codes for all generated
    points of any accepted frame, even if the frame itself is uncountable. -/
theorem lim_codes (h : rf_law Q e o) (s : Start Q e f o) :
    ∃ D, lim_listing Q e f o D := by
  refine ⟨fun n x => ge_read Q e f o (series.put n) x,?_,?_,?_⟩
  · intro n
    obtain ⟨x,v⟩ := ge_total h s (series.put n)
    exact ⟨x,v,fun _ w => ge_read_single h s w v⟩
  · exact fun _ _ v => (ge_iff h s _).mp ⟨_,v⟩
  intro x cx
  obtain ⟨a,p⟩ := (ge_iff h s x).mpr cx
  refine ⟨series.key a,?_⟩
  change ge_read Q e f o (series.put (series.key a)) x
  rw [series.put_key]
  exact p

#print axioms lim_codes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
