import SymmetryTrackRank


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

/-- Direct reconstruction from Q and the unit. All dependence on the
    auxiliary direction disappears from the comparison table. -/
theorem sx_table (st : Start Q e f o) : RealizesTable Q e f o (Dual Q e true) := by
  have a := (start_iff.mp st).realizes
  have eq := a.dual
  have g := eq.edges
  obtain ⟨d,val⟩ := dual_tests_datum.mp a.1
  exact ⟨dual_tests_datum.mpr ⟨move_tests d g,fun x y z =>
    (eq x y z).symm.trans ((val x y z).trans (g.dual e true x y z))⟩,
    fun x y => (a.2 x y).trans (g x y)⟩

theorem sx_dual (st : Start Q e f o) :
    let A := Dual Q e true
    ReturnsAt A e f o ∧ Equivalent Q (Links A) ∧
    Agree (ReadQ A) (Projective.quadrance Q e true) ∧
    Agree (ReadS A) (Projective.spread Q e true) := by
  have a := sx_table st
  have r := datum_returns_at a.1
  exact ⟨r,fun x y => (a.2 x y).trans (r.expand.edges x y).symm,a.readings⟩

/-- The whole table fixes its unit and its scale. The binary graph
    need not fix the unit. -/
theorem sx_scale (st : Start Q e f o) :
    let A := Dual Q e true
    (∀ a b c, ReturnsAt A a b c → c=o ∧ a=e) ∧
    (∀ c, (∀ x y z, A x y z → ∃ w, Times (Links A) e f c z w ∧ A x y w) ↔ c=e) ∧
    ∃ t d, Plus (Links A) e f e e t ∧ A e e d ∧
      ∀ n : Nat, Power (Links A) e f t n d ↔ n=3 := by
  have r := (sx_dual st).1
  obtain ⟨t,_,d,two,_,_,_,row,_⟩ := Temperature.first r
  exact ⟨fun _ _ _ u => r.source.chart_marks u.source,r.scale_only,
    t,d,two,row,bn_unit_degree r two row⟩

theorem sx_solution (st : Start Q e f o) (rep : rl_round Q e o) :
    cl_datum (Dual Q e true) :=
  ((sx_binary.trans (br_all (sx_dual st).1 (sx_dual st).2.1))).mp
    ⟨e,o,sx_env_of st,sx_return_of st,rep⟩

#print axioms sx_table
#print axioms sx_dual
#print axioms sx_scale
#print axioms sx_solution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
