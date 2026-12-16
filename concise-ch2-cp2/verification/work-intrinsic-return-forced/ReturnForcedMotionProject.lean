import ReturnPolarityExample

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

/-- A calibrated motion always displaces the exceptional row. -/
theorem fj_displace (g : gr_base Q e o M) :
    ∃ P x, Generation.Parallel Q P ∧ P o x ∧ ¬ SameRow Q o x :=
  ⟨_,_,g.2.1.1,g.2.1.2.1,fun row => ex_live_e g.1 g.2.1
    (fun t et => (gr_origin g).1 t ((row t).mpr et))⟩

/-- The contact alternative recovers an axial representative for
    every point. A quiet point uses the origin. An active point is
    matched at one axial contact using the two halves of a pair. -/
theorem fj_proj (g : gr_base Q e o M) (x : X) :
    ∃ a, Radial Q e a ∧ Same Q e x a := by
  have z := (gr_origin g).1
  have ne := ex_live_e g.1 g.2.1
  have s := sx_graph g.1 z ne
  have ax := gr_axes g.1 z ne (gr_local g)
  have ho := (s.origin o).mp z
  obtain ⟨t,rt,et⟩ := (g.2.1.2.2 _ _ g.2.1.2.1).resolve_left (z e)
  rcases ex_decide g.1 g.2.1 (gr_local g).1 x with ⟨w,rw,xw⟩|q
  · have pt := (ax.1 t ⟨_,(s.radial _ _).mp rt,fun _ => Iff.rfl⟩).resolve_left
      (fun eq => z e (eq ▸ g.1 _ _ et))
    have pw := (ax.1 w ⟨_,(s.radial _ _).mp rw,fun _ => Iff.rfl⟩).resolve_left
      (fun eq => z x (eq ▸ g.1 _ _ xw))
    obtain ⟨U,V,m,tw⟩ := pair_then (pair_back pt) pw
    obtain ⟨a,ea⟩ := m.2.1.1 e
    have pa : Partner (sx_edges Q e o) e a := ⟨_,_,m.swap,ea⟩
    have h := sx_same_contact ho ax ((s.radial _ _).mp rw) ((s _ _).mp xw)
      (links_swap ((m.link tw ea).mp (links_swap ((s _ _).mp et))))
    exact ⟨a,(s.radial _ _).mpr (ax.2 _ _ (pair_self _ e) pa),fun i ri =>
      (s _ _).trans ((h i ((s.radial _ _).mp ri)).trans (s _ _).symm)⟩
  exact ⟨o,zero_axis z,fun i ri =>
    ⟨fun h => (q i ri h).elim,fun h => (z i h).elim⟩⟩

#print axioms fj_displace
#print axioms fj_proj
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
