import ReturnResidualCommute
import ReturnResidualTurn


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

/-- The new input uses the surviving incidence only for common
    motions and for the two special kinds of probes on a turn.
    There is no order test on any path. -/
def rs_input (Q : X → X → Prop) (e o : X) :=
  (∀ x y, Q x y → Q y x) ∧ e≠o ∧ ge_shift Q e o ∧ rs_paths Q e o ∧
    rs_test Q ∧ ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y ∧ rs_turn Q D

theorem rs_weaken (c : ge_cross Q e D D) (m : sc_pair Q M N) : rs_edge Q M N D := by
  obtain ⟨x,y,v,w,t,ex,ey,yv,xw,wt,vt⟩ := c M N m
  exact ⟨e,x,v,t,ex,⟨y,ey,yv⟩,⟨w,xw,wt⟩,vt⟩

theorem rs_cross (g : ir_base Q e o) (c : sc_cycle Q e o) (m : sc_pair Q M N) :
    ge_cross Q e M N := by
  obtain ⟨_,_,_,_,xe,_⟩ := (rb_conditions g c).2.1
  exact ge_pair_cross (g.1 _ _ xe)
    (ge_prior g.1 g.2.1 (sc_live g.1 g.2.2.1) (rb_local_of g c)) m

theorem rs_restrict (g : ir_base Q e o) (c : sc_cycle Q e o) :
    rs_input Q e o := by
  obtain ⟨sym,neq,shift,paths,rot⟩ := ct_marked.mpr ⟨g,c⟩
  refine ⟨sym,neq,shift,rs_forget paths,fun _ _ m d => rs_weaken (rs_cross g c d) m,?_⟩
  intro x
  obtain ⟨y,D,d,xy,al,cr⟩ := rot x
  exact ⟨y,D,d,xy,al,fun _ m => rs_weaken cr m,fun _ m => rs_weaken cr m⟩

#print axioms rs_input
#print axioms rs_weaken
#print axioms rs_cross
#print axioms rs_restrict
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
