import ReturnExcModels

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


theorem gr_orient (s : Equivalent Q (Links (sx_edges Q e o)))
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) : Orient (sx_edges Q e o) e := by
  intro x
  obtain ⟨a,D,d,xa,ea⟩ := turn x
  have t : Transport (sx_edges Q e o) D := by
    refine ⟨d.left,d.right,?_⟩
    intro u v b c ub vc
    exact sx_rows (d.edge ub vc) (d.origin ub)
  exact ⟨a,⟨D,t,xa⟩,(aligned_change s _ _).mp ea⟩

theorem gr_axes (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (loc : ct_axis Q e o) : AxisOrbit (sx_edges Q e o) e o := by
  have s := sx_graph sym zero ne
  apply rl_axes_from _ ((s.origin o).mp zero) (fun z => ne ((s.origin e).mpr z))
  intro a ra
  rcases loc.2 a ((s.radial _ _).mpr ra) with eq|⟨⟨_,_,m,ea⟩,pin⟩
  · exact .inl eq
  exact .inr ⟨⟨_,_,sc_link sym s m,ea⟩,fun b row =>
    pin b fun t => (s a t).trans ((row t).trans (s b t).symm)⟩

#print axioms gr_orient
#print axioms gr_axes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
