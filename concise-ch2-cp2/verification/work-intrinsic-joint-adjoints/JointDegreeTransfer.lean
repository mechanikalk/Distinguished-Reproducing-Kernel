import JointDegreePowers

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
open NativeIncidencePlane (Power)

open ScriptSign
variable {L : X → X → X → Prop}

/-- Linked history is insensitive to the exponent whenever both inputs
    are orbit sources at the same incidence. No exact return is used. -/
theorem joint_degree_history (s : OrbitSource K e f o) (t : OrbitSource L i j k)
    (a : Equivalent (Links K) (Links L)) (history : script_sign_history K) :
    script_sign_history L := by
  intro S batch live old
  obtain ⟨A,B,ab,fresh,m,prior,first,second⟩ := history S batch live
    (fun m h => (s.same_pairs t a _ _).mpr (old m h))
  exact ⟨A,B,(s.same_pairs t a _ _).mp ab,fresh,m,prior,first,second⟩

/-- Symmetry, linked motions and history persist across all
    positive generated powers, even those that fail exact return. -/
theorem joint_degree_transport (s : OrbitSource K e f o)
    (m : SuccessorPoint (Links K) e j) :
    let L := AtIndex (Links K) e f o j
    (∀ D, (Transport K D ↔ Transport L D) ∧ (Coupled K D ↔ Coupled L D)) ∧
    (∀ M N, LinkedPair K M N ↔ LinkedPair L M N) ∧
    (script_sign_history K ↔ script_sign_history L) := by
  obtain ⟨t,a⟩ := power_source s.diagonal.tests m
  exact ⟨s.same_symmetries t a,s.same_pairs t a,
    joint_degree_history s t a,joint_degree_history t s a.reverse⟩

#print axioms joint_degree_history
#print axioms joint_degree_transport
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
