import ReturnHalfBase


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

open Concise.FieldModel Concise.FieldModel.Ordered

/-- A natural bound computed at one stage is the same numeral in the union. -/
theorem hr_tower_count (T : Tower) (m n : Nat) :
    letI := T.model
    Mesh.count T.Limit n = T.atStage m (numeral (T.At m) n) := by
  letI := T.model
  induction n with
  | zero => exact T.zero_at m
  | succ n ih =>
    change T.add (Mesh.count T.Limit n) T.one = _
    rw [ih,T.one_at m,T.at_add]
    rfl

/-- Read the scalar at a finite stage and bound it there. The positive
    difference has a square root somewhere in the same tower. -/
theorem hr_tower (A : Floor) :
    let T := cu_series A
    letI := T.model
    ∀ x : T.Limit, ∃ n, Mesh.Square (Mesh.count T.Limit n + -x) := by
  intro T
  letI := T.model
  intro x
  obtain ⟨m,a,rfl⟩ := T.represent x
  have bound : Bounded (T.At m) := (cu_levels A m).A.bound
  obtain ⟨n,hn⟩ := bound a
  refine ⟨n,?_⟩
  change ∃ y, T.mul y y = T.add (Mesh.count T.Limit n) (T.neg (T.atStage m a))
  rw [hr_tower_count T m n,T.at_neg,T.at_add]
  exact cu_positive_root A m _ hn

#print axioms hr_tower_count
#print axioms hr_tower
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
