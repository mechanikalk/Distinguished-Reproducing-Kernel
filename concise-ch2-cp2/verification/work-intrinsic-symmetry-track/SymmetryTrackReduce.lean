import SymmetryTrackDetect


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

theorem sx_reach_move {R : X → X → Prop} (s : Equivalent Q R) (h : sx_reach Q e f) :
    sx_reach R e f := fun x => (h x).imp
  (fun ⟨t,r,k⟩ => ⟨t,(s.radial _ _).mp r,(s _ _).mp k⟩) (aligned_change s _ _).mp

theorem sx_position (s : Equivalent Q (Links K))
    (turn : ∀ x, ∃ y D, ProbeSymmetry Q D ∧ D x y ∧ Aligned Q e y) : RawOrient K e := by
  apply sx_orient
  intro x
  obtain ⟨y,D,d,xy,ay⟩ := turn x
  exact ⟨y,D,bn_move_symmetry s d,xy,(aligned_change s _ _).mp ay⟩

theorem sx_reduce (sym : ∀ x y, Q x y → Q y x) (thin : Thin Q) (zero : Origin Q o)
    (step : ∃ M a, Slide Q f M ∧ M a o ∧ M o e ∧ Q a e)
    (turn : ∀ x, ∃ y D, ProbeSymmetry Q D ∧ D x y ∧ Aligned Q e y)
    (reach : sx_reach Q e f) (one : rl_once Q e o) : sx_base Q e f o := by
  obtain ⟨M,a,m,ao,oe,ae⟩ := id step
  have ne : ¬ Origin Q e := fun z => z _ (sym _ _ ae)
  let A := sx_edges Q e o
  have s : Equivalent Q (Links A) := sx_graph sym zero ne
  have ho := (s.origin o).mp zero
  have live := fun h => ne ((s.origin e).mpr h)
  have ax := sx_axis s zero ne one
  have sl := bn_move_slide s m
  have reach' := sx_reach_move s reach
  obtain ⟨t,pt,et⟩ := sx_contact ho live ax sl oe ao ((s _ _).mp ae) reach'
  refine ⟨sym,thin,zero,step,?_,turn,?_⟩
  · intro x
    obtain ⟨u,ru,k⟩ := sx_project ho ax sl oe pt et reach' x
    exact ⟨u,(s.radial _ _).mpr ru,(s.same _ _ _).mpr k⟩
  intro x off
  exact (s.origin x).mpr (sx_detect ho live ax pt et (sx_position s turn) reach' x
    (fun t r h => off t (r.imp (s.radial e t).mpr (s.radial f t).mpr) ((s x t).mpr h)))

#print axioms sx_reach_move
#print axioms sx_position
#print axioms sx_reduce
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
