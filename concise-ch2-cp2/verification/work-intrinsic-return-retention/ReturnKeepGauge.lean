import ReturnShiftSelection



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


/-- At the origin every nonzero point of the axis serves as the
    reference. The quadrance is zero and the complementary reading is
    the chosen point itself. -/
theorem kp_gauge (p : Spine Q e f o) (rz : Radial Q e z) (nz : ¬ Origin Q z) :
    Measure Q z true o o o z := by
  have unit : Radial Q z z := .inl rfl
  have zero : Radial Q z o := zero_axis p.origin
  have sum := (Seed.moves p.incidence p.moves).plus_zero rz p.origin
  have add : Projective.plus Q z z o z :=
    ⟨unit,zero,unit,((p.incidence.projective_plus p.moves _ _ _).mpr sum).2.2.2⟩
  have prod : Projective.times Q z z z z :=
    ⟨unit,unit,unit,Eq,identity_dilation Q,rfl,rfl⟩
  have pair : Projective.pairing Q z o o o :=
    ⟨zero,fun _ _ _ => ⟨fun h => (p.origin _ h).elim,fun h => (p.origin _ h).elim⟩⟩
  have hit : Projective.form Q z true o o z := ⟨o,pair,add⟩
  exact ⟨z,z,z,z,z,z,hit,hit,prod,nz,hit,hit,prod,prod,add⟩

#print axioms kp_gauge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
