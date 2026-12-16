import SymmetryTrackNecessary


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

/-- A two-label auxiliary relation. The only recorded facts are
    incidence and the absence of an entire row. -/
def sx_edges (Q : X → X → Prop) (e o x y z : X) :=
  (Q x y ∧ z=o) ∨ (Origin Q x ∧ z=e)

theorem sx_graph (sym : ∀ x y, Q x y → Q y x) (ho : Origin Q o)
    (ne : ¬ Origin Q e) : Equivalent Q (Links (sx_edges Q e o)) := by
  have step {a b : X} (ed : KernelEdges (sx_edges Q e o) a b) : Q a b := by
    obtain ⟨z,w,h,k⟩ := ed
    rcases h with ⟨hit,_⟩|⟨_,rfl⟩
    · exact hit
    rcases k o with ⟨off,_⟩|⟨bad,_⟩
    · exact (ho _ (sym _ _ off)).elim
    exact (ne bad).elim
  intro x y
  exact ⟨fun hit => .inl ⟨o,e,.inl ⟨hit,rfl⟩,fun _ => .inr ⟨ho,rfl⟩⟩,
    fun edge => edge.elim step (fun h => sym _ _ (step h))⟩

theorem sx_vertex (ho : Origin Q o) : ConstantRow (sx_edges Q e o) o e :=
  fun _ => .inr ⟨ho,rfl⟩

theorem sx_rows (edge : Q x y ↔ Q u v) (zero : Origin Q x ↔ Origin Q u) (z : X) :
    sx_edges Q e o x y z ↔ sx_edges Q e o u v z :=
  or_congr (and_congr edge Iff.rfl) (and_congr zero Iff.rfl)

theorem sx_keep (s : Equivalent Q (Links (sx_edges Q e o)))
    (d : Coupled (sx_edges Q e o) D) : Transport (sx_edges Q e o) D := by
  refine ⟨d.1,d.2.1,?_⟩
  intro x y a b xa yb
  exact sx_rows ((s _ _).trans ((d.bridge.edge xa yb).trans (s _ _).symm))
    ((s.origin _).trans ((d.bridge.origin xa).trans (s.origin _).symm))

theorem sx_shift_pair (s : Equivalent Q (Links (sx_edges Q e o)))
    (m : rl_pair (Links (sx_edges Q e o)) M N) :
    LinkedPair (sx_edges Q e o) M N := by
  have edge {x y u v : X} (xu : M x u) (yv : N y v) : Q x y ↔ Q u v :=
    (s x y).trans ((pr_edge (m.2.2 xu yv).1).trans (s u v).symm)
  have flipEdge {x y u v : X} (xu : M x u) (yv : N y v) : Q y x ↔ Q v u :=
    (s y x).trans ((pr_edge (m.2.2 xu yv).2).trans (s v u).symm)
  have origin {R S : X → X → Prop} (src : ∀ x, ∃ y, S x y) (dst : ∀ y, ∃ x, S x y)
      (read : ∀ {i j a b}, R i a → S j b → (Q i j ↔ Q a b))
      {x u} (xu : R x u) : Origin Q x ↔ Origin Q u := by
    constructor
    · intro hx v uv
      obtain ⟨y,yv⟩ := dst v
      exact hx y ((read xu yv).mpr uv)
    intro hu y xy
    obtain ⟨v,yv⟩ := src y
    exact hu v ((read xu yv).mp xy)
  exact ⟨m.1,m.2.1,fun xu yv z =>
    ⟨sx_rows (edge xu yv) (origin m.2.1.1 m.2.1.2.1 (fun a b => edge a b) xu) z,
     sx_rows (flipEdge xu yv) (origin m.1.1 m.1.2.1 (fun a b => flipEdge b a) yv) z⟩⟩

#print axioms sx_edges
#print axioms sx_graph
#print axioms sx_vertex
#print axioms sx_rows
#print axioms sx_keep
#print axioms sx_shift_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
