import ReturnFocusAction
import ReturnFocusAxes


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

/-- Read one output column against every paired probe presented by
    its two point parameters. -/
def fc_column (Q : X → X → Prop) (e k a x y : X) :=
  ∀ i j, sc_pair Q (fc_trace Q e i) (fc_trace Q e j) →
    (ProbeHit Q (fc_trace Q e i) x k ↔ ProbeHit Q (fc_trace Q e i) y a)

def fc_rotation (Q : X → X → Prop) (e f a b x y : X) :=
  fc_column Q e e a x y ∧ fc_column Q e f b x y

theorem fc_column_same (g : ir_base Q e o) (c : sc_cycle Q e o)
    (access : ∀ t, Radial Q k t → t=o ∨ ∃ M N, sc_pair Q M N ∧ M k t)
    (l : fc_column Q e k a x z) (r : fc_column Q e k a y z) : Same Q k x y := by
  intro t rt
  rcases access t rt with eq|⟨M,N,m,kt⟩
  · subst t
    exact ⟨fun h => (g.2.1 _ (g.1 _ _ h)).elim,fun h => (g.2.1 _ (g.1 _ _ h)).elim⟩
  obtain ⟨i,ei⟩ := m.1.1 e
  obtain ⟨j,ej⟩ := m.2.1.1 e
  have p := fc_pair g c m ei ej
  have hit := rb_hit g.1 p (fc_trace_of m ei kt)
  exact (hit x).symm.trans ((l i j p).trans ((r i j p).symm.trans (hit y)))

theorem fc_rotation_of (t : sc_turn Q D) (ea : D e a) (fb : D f b) (xy : D x y) :
    fc_rotation Q e f a b x y :=
  ⟨fun _ _ => t.2.2 xy ea _ _,fun _ _ => t.2.2 xy fb _ _⟩

theorem fc_bridge (g : ir_base Q e o) (c : sc_cycle Q e o)
    (sep : ∀ x y, Same Q e x y → Same Q f x y → SameRow Q x y)
    (ax : ∀ t, Radial Q e t → t=o ∨ ∃ M N, sc_pair Q M N ∧ M e t)
    (ay : ∀ t, Radial Q f t → t=o ∨ ∃ M N, sc_pair Q M N ∧ M f t)
    (t : sc_turn Q D) (ea : D e a) (fb : D f b) :
    Bridge Q Q (fc_rotation Q e f a b) := by
  refine ⟨fun x => (t.1 x).imp fun _ h => fc_rotation_of t ea fb h,
    fun y => (t.2.1 y).imp fun _ h => fc_rotation_of t ea fb h,?_⟩
  intro x y u v xu yv
  obtain ⟨i,iu⟩ := t.2.1 u
  obtain ⟨j,jv⟩ := t.2.1 v
  have pull {z w k} (h : fc_rotation Q e f a b z w) (d : D k w) :
      SameRow Q z k :=
    sep _ _ (fc_column_same g c ax h.1 (fc_rotation_of t ea fb d).1)
      (fc_column_same g c ay h.2 (fc_rotation_of t ea fb d).2)
  have xi := pull xu iu
  have yj := pull yv jv
  exact (xi y).trans (Iff.trans
    ⟨fun h => g.1 _ _ ((yj i).mp (g.1 _ _ h)),fun h => g.1 _ _ ((yj i).mpr (g.1 _ _ h))⟩
    (rb_turn_edge g.1 t iu jv))

#print axioms fc_column
#print axioms fc_rotation
#print axioms fc_column_same
#print axioms fc_rotation_of
#print axioms fc_bridge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
