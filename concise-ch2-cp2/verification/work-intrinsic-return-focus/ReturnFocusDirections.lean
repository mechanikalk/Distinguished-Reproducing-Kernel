import ReturnFocusRead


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

/-- No relation variables are quantified. A transverse point f
    suffices for every turn. Two images specify each turn. -/
def fc_directions (Q : X → X → Prop) (e o : X) :=
  ∃ f, ∀ x, ∃ y a b,
    let T := fc_rotation Q e f a b
    (∀ z, ∃ v, T z v) ∧ (∀ v, ∃ z, T z v) ∧
    (∀ {s t u v}, T s u → T t v → (Q s t ↔ Q u v)) ∧ T x y ∧ Radial Q e y ∧
    ∀ h, Radial Q e h → h=o ∨
      ∃ i, sc_pair Q (fc_trace Q e h) (fc_trace Q e i) ∧
        fc_trace Q e h e h ∧ rs_edge Q (fc_trace Q e h) (fc_trace Q e i) T

theorem fc_directions_read (q : fc_directions Q e o) : fc_turns Q e o := by
  obtain ⟨f,w⟩ := q
  intro x
  obtain ⟨y,a,b,l,r,d,xy,ry,h⟩ := w x
  refine ⟨y,fc_rotation Q e f a b,⟨l,r,d⟩,xy,ry,?_⟩
  intro t rt
  exact (h t rt).imp id fun ⟨i,m,et,w⟩ => ⟨_,_,m,et,w⟩

theorem fc_directions_of (g : ir_base Q e o) (c : sc_cycle Q e o) :
    fc_directions Q e o := by
  obtain ⟨sym,neq,_,h,turns⟩ := ct_marked.mpr ⟨g,c⟩
  have ne := sc_live sym g.2.2.1
  have loc := ct_first sym ne neq h
  obtain ⟨f,sep,ax,ay⟩ := fc_axes g c
  refine ⟨f,?_⟩
  intro x
  obtain ⟨y,T,d,xy,al,w⟩ := turns x
  have t := ct_turn sym ne neq loc d w
  obtain ⟨a,ea⟩ := d.left e
  obtain ⟨b,fb⟩ := d.left f
  have r := fc_bridge g c sep ax ay t ea fb
  refine ⟨y,a,b,r.left,r.right,fun u v => r.edge u v,
    fc_rotation_of t ea fb xy,ct_aligned neq loc al,?_⟩
  intro v rv
  rcases ax v rv with eq|⟨M,N,m,ev⟩
  · exact .inl eq
  obtain ⟨i,ei⟩ := m.2.1.1 e
  exact .inr ⟨i,fc_pair g c m ev ei,fc_trace_of m ev ev,fc_enlarge
    (fun q => fc_trace_of m ev q) (fun q => fc_trace_of (sc_swap sym m) ei q)
    (fun q => fc_rotation_of t ea fb q) (rs_weaken w m)⟩

#print axioms fc_directions
#print axioms fc_directions_read
#print axioms fc_directions_of
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
