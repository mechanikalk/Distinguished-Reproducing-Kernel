import ReturnCalMeasure
import ReturnCalReturn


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

/-- Every measured pair persists along an arbitrary finite run. -/
theorem ca_stable (r : ReturnsAt K e f o) (path : dg_run K L) :
    Agree K L ∧ Agree (ReadQ K) (ReadQ L) := by
  obtain ⟨eq,w,_⟩ := dg_progress (datum_full r.datum) path
  obtain ⟨u,v,z,s⟩ := comparison_one.mp w
  have same := datum_functional s.datum o z e u ((eq o z e).mp (r.1.1 z)) (positive_column s o)
  subst u
  obtain ⟨p,a,b,ag⟩ := geometry r
  obtain ⟨p',a',b',ag'⟩ := geometry s
  have q := (read_both p a b true ag).1
  have q' := (read_both p' a' b' true ag').1
  have g : Equivalent (Links K) (Links L) := fun x y => or_congr (eq.edges x y) (eq.edges y x)
  exact ⟨eq,fun x y z => (q x y z).trans ((g.quadrance e true x y z).trans (q' x y z).symm)⟩

/-- Fix the label and the common quadrance before any history is given.
    A witness outside that history works in every subsequent evaluation. -/
theorem ca_history (r : ReturnsAt K e f o) :
    ca_sentence K ↔
      ∀ x, x≠o → ∃ t q, ∀ S : X → Prop, Batch S →
        ∃ y, (∀ z, S z → ¬ SameRow (Links K) y z) ∧
          ∀ L, dg_run K L → L y x t ∧ L y y t ∧ ReadQ L o y q ∧ ReadQ L y x q := by
  constructor
  · intro h x nx
    obtain ⟨z,t,hz,_⟩ := (ca_test r).mp h x o o nx
    obtain ⟨_,_,q,oz,_⟩ := (ca_quadrance r).mp hz
    refine ⟨t,q,?_⟩
    intro S fs
    obtain ⟨y,u,hy,fresh⟩ := (ca_extend r).mp h x nx S fs
    obtain rfl := ca_unique r hz hy
    obtain ⟨yx,yy,a,oy,yx'⟩ := (ca_quadrance r).mp hy
    obtain rfl := ca_equal r hz hy oz oy
    refine ⟨_,fresh,?_⟩
    intro L path
    obtain ⟨eq,read⟩ := ca_stable r path
    exact ⟨(eq _ _ _).mp yx,(eq _ _ _).mp yy,(read _ _ _).mp oy,(read _ _ _).mp yx'⟩
  intro h
  apply (ca_extend r).mpr
  intro x nx S fs
  obtain ⟨t,q,choose⟩ := h x nx
  obtain ⟨y,fresh,all⟩ := choose S fs
  obtain ⟨yx,yy,oy,yx'⟩ := all K (fun _ base _ => base)
  exact ⟨_,_,(ca_quadrance r).mpr ⟨yx,yy,q,oy,yx'⟩,fresh⟩

#print axioms ca_stable
#print axioms ca_history
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
