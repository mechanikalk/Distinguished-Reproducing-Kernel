import ReturnReflexExamples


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

/-- Each point has an axial representative with the same readings on that axis. -/
def tn_project (Q : X → X → Prop) (e : X) :=
  ∀ x, ∃ a, Radial Q e a ∧ Same Q e x a

/-- Project the predecessor once to obtain a reference contact. Every live
    axial representative inherits that contact by a paired motion. -/
theorem tn_split (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (sh : sc_shift Q e o) (ax : pj_axis Q e o) (proj : tn_project Q e) (x : X) :
    (∃ t, Radial Q e t ∧ Q x t) ∨ sx_quiet Q e x := by
  obtain ⟨a,ra,xa⟩ := proj x
  rcases ax a ra with eq|⟨⟨_,_,pair,ea⟩,_⟩
  · subst a
    exact .inr fun t rt xt => zero t ((xa t rt).mp xt)
  obtain ⟨_,c,_,_,ce,_⟩ := sh
  obtain ⟨t,rt,ct⟩ := proj c
  have et := sym _ _ ((ct e (.inl rfl)).mp ce)
  obtain ⟨u,tu⟩ := pair.2.1.1 t
  have au := (pair.2.2 ea tu).mp et
  obtain ⟨v,rv,row⟩ := (pair.2.1.2.2 tu e).mp ⟨t,rt,fun _ => Iff.rfl⟩
  exact .inl ⟨v,rv,(xa v rv).mpr (sym _ _ ((row a).mpr (sym _ _ au)))⟩

theorem tn_project_of (g : sc_base Q e o) (ax : pj_axis Q e o) : tn_project Q e :=
  ev_project g ax

#print axioms tn_project
#print axioms tn_split
#print axioms tn_project_of
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
