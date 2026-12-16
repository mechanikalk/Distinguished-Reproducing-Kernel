import ReturnFocusEdge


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

/-- An unmarked incidence after two applications of a common motion. -/
def fc_loop (Q : X → X → Prop) :=
  ∃ D x y z, sc_pair Q D D ∧ D x y ∧ D y z ∧ Q z x

variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop} {E O A B Z : Y}

theorem fc_loop_map (g : Bridge Q R G) (l : fc_loop Q) : fc_loop R := by
  obtain ⟨D,x,y,z,d,xy,yz,zx⟩ := l
  obtain ⟨a,xa⟩ := g.left x
  obtain ⟨b,yb⟩ := g.left y
  obtain ⟨c,zc⟩ := g.left z
  exact ⟨_,a,b,c,ir_pair g d,⟨x,y,xa,yb,xy⟩,⟨y,z,yb,zc,yz⟩,(g.edge zc xa).mp zx⟩

theorem fc_loop_phase (p : Spine Q e f o) (anc : Anchor Q e) (l : fc_loop Q) :
    ∃ i, AxialPhase Q e f o i := by
  obtain ⟨D,x,y,z,d,xy,yz,zx⟩ := l
  obtain ⟨i,ei⟩ := d.1.1 e
  exact ⟨i,(fc_phase p anc d ei xy yz zx).2⟩

theorem fc_loop_iff (r : ReturnsAt K e f o) : fc_loop (Links K) ↔ ct_pair r.spine := by
  refine Iff.trans ?_ ((contact_central r).trans (ct_cycle r))
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => and_congr (mi_central r) Iff.rfl

theorem fc_loop_of (g : ir_base Q e o) (c : sc_cycle Q e o) : fc_loop Q := by
  obtain ⟨Y,R,G,E,F,O,st,d,_,_,_,_,_,_,_,_,_,_,_,pair,_⟩ :=
    rs_solution (rs_restrict g c)
  obtain ⟨r,s,_⟩ := sx_dual st
  exact fc_loop_map d.flip (fc_loop_map (ex_equiv s).flip ((fc_loop_iff r).mpr pair))

#print axioms fc_loop
#print axioms fc_loop_map
#print axioms fc_loop_phase
#print axioms fc_loop_iff
#print axioms fc_loop_of
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
