import ReturnFocusAction
import ReturnFocusPath
import ReturnFocusLoop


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

/-- The three maps in a meeting are specified by points. -/
def fc_walk (Q : X → X → Prop) (e a b d : X) :=
  ∃ z k, sc_pair Q (fc_trace Q e z) (fc_trace Q e k) ∧
    sc_pair Q (fc_trace Q e d) (fc_trace Q e d) ∧
    fc_trace Q e z e z ∧ fc_trace Q e k b z ∧ fc_trace Q e d b a

def fc_points (Q : X → X → Prop) (e o : X) :=
  ∀ a h, Radial Q e a → Radial Q e h → a=o ∨ h=o ∨
    ∃ b k d j, fc_walk Q e a b d ∧ fc_walk Q e h k j ∧
      (b=e → k=e → rs_edge Q (fc_trace Q e d) (fc_trace Q e d) (fc_trace Q e j))

def fc_double (Q : X → X → Prop) (e : X) :=
  ∃ d x y z, sc_pair Q (fc_trace Q e d) (fc_trace Q e d) ∧
    fc_trace Q e d x y ∧ fc_trace Q e d y z ∧ Q z x

theorem fc_walk_read (h : fc_walk Q e a b d) : fc_path Q e a b (fc_trace Q e d) := by
  obtain ⟨z,k,m,n,t⟩ := h
  exact ⟨_,_,z,m,n,t⟩

theorem fc_walk_of (g : ir_base Q e o) (c : sc_cycle Q e o)
    (w : fc_path Q e a b D) :
    ∃ d, fc_walk Q e a b d ∧ ∀ x y, D x y → fc_trace Q e d x y := by
  obtain ⟨M,N,z,m,t,ez,bz,ba⟩ := w
  obtain ⟨k,ek⟩ := m.2.1.1 e
  obtain ⟨d,ed⟩ := t.1.1 e
  exact ⟨d,⟨z,k,fc_pair g c m ez ek,fc_pair g c t ed ed,fc_trace_of m ez ez,
    fc_trace_of (sc_swap g.1 m) ek bz,fc_trace_of t ed ba⟩,fun _ _ => fc_trace_of t ed⟩

theorem fc_points_read (h : fc_points Q e o) : fc_targets Q e o := by
  intro a t ra rt
  apply (h a t ra rt).imp id
  exact fun q => q.imp id fun ⟨b,k,d,j,u,v,w⟩ =>
    ⟨b,k,_,_,fc_walk_read u,fc_walk_read v,w⟩

theorem fc_points_of (g : ir_base Q e o) (c : sc_cycle Q e o) : fc_points Q e o := by
  intro a t ra rt
  rcases fc_targets_of g c a t ra rt with eq|eq|⟨b,k,D,C,u,v,w⟩
  · exact .inl eq
  · exact .inr (.inl eq)
  obtain ⟨d,i,l⟩ := fc_walk_of g c u
  obtain ⟨j,s,r⟩ := fc_walk_of g c v
  exact .inr (.inr ⟨b,k,d,j,i,s,fun x y =>
    fc_enlarge (fun h => l _ _ h) (fun h => l _ _ h) (fun h => r _ _ h) (w x y)⟩)

theorem fc_double_read (h : fc_double Q e) : fc_loop Q := by
  obtain ⟨_,x,y,z,m,t⟩ := h
  exact ⟨_,x,y,z,m,t⟩

theorem fc_double_of (g : ir_base Q e o) (c : sc_cycle Q e o) : fc_double Q e := by
  obtain ⟨D,x,y,z,d,xy,yz,zx⟩ := fc_loop_of g c
  obtain ⟨a,ea⟩ := d.1.1 e
  exact ⟨a,x,y,z,fc_pair g c d ea ea,fc_trace_of d ea xy,fc_trace_of d ea yz,zx⟩

#print axioms fc_walk
#print axioms fc_points
#print axioms fc_double
#print axioms fc_walk_read
#print axioms fc_walk_of
#print axioms fc_points_read
#print axioms fc_points_of
#print axioms fc_double_read
#print axioms fc_double_of
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
