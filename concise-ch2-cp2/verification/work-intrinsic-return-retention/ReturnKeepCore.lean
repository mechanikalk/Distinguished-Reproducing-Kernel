import ReturnKeepLoop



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


variable {L A B : X → X → X → Prop}

/-- The extra test concerns cells of the returned comparison. -/
theorem kp_complete_datum : Thin Q ∧ ir_datum Q ↔
    ∃ K L A, Equivalent Q (Links K) ∧ kp_loop K L A ∧ ptl_cells A := by
  constructor
  · intro full
    obtain ⟨e,o,L,A,r,s,v,w,_⟩ := kp_datum.mp full
    have start := kp_edges_back r v
    have h : kp_loop (kp_seed Q e o) L A := ⟨r,s,fun x y => (start x y).symm.trans (v x y),
      fun x y => (v x y).symm.trans (w x y)⟩
    exact ⟨_,_,_,start,h,(kp_cells (kp_returns h) w).mp full⟩
  rintro ⟨K,L,A,v,h,cells⟩
  have g : Equivalent Q (Links A) := fun x y => (v x y).trans ((kp_shorten h).2.2 x y)
  exact (kp_cells (kp_returns h) g).mpr cells

/-- The recurrence, selection, calibration, chart, logic and the test
    for the stronger datum can be read back at every finite depth. -/
theorem kp_record (h : kp_loop K L A) :
    ∃ e f o, ∀ n : Nat,
      fold_record A n (kp_loop K L A ∧ Start (Links K) e f o ∧
        ReturnsAt A e f o ∧ WholeComparison A ∧ Agree A (Dual (Links K) e true) ∧
        Agree (sh_table A) (Dual (Links K) e false) ∧ Partners A (sh_table A) e f o ∧
        (∀ a, dg_uniform A a ↔ a=e) ∧ IntrinsicChart A e f o ∧ PointLogic A ∧
        ((Thin (Links K) ∧ ir_datum (Links K)) ↔ ptl_cells A)) ∧
      fold_record A n (∀ k : Nat, ∀ P : Prop, fold_record A k P ↔ P) := by
  obtain ⟨e,f,o,st,_,_,_,all⟩ := kp_select h
  obtain ⟨_,r,w,g,u,du,uniform,_⟩ := all _ h.2.1
  refine ⟨e,f,o,?_⟩
  intro n
  obtain ⟨_,_,_,_,_,_,rules⟩ := fr_record r n
  exact ⟨fold_write r n _ ⟨h,st,r,w,g,u,du,uniform,r.source.intrinsic_chart,
     r.source.point_logic,kp_cells w (kp_shorten h).2.2⟩,rules⟩

/-- Erase all but the incidence and unit row of any returning kernel.
    Two successive evaluations give back the original comparison. -/
theorem kp_start_run (r : ReturnsAt K e f o) :
    ∃ L A, kp_loop (kp_seed (Links K) e o) L A ∧ Agree L K ∧ Agree A K ∧
      Subtable (kp_seed (Links K) e o) L ∧ ¬ Subtable L (kp_seed (Links K) e o) := by
  have st := dual_tests_start.mp (links_tests r.datum)
  obtain ⟨L,h,g,whole,⟨z,cell⟩,miss⟩ := kp_proper st
  obtain ⟨A,s,_⟩ := one_reply.mp whole
  have next := kp_retain whole s
  have lk : Agree L K := fun x y d => (g x y d).trans ((geometry r).2.2.2 x y d).symm
  exact ⟨L,A,⟨h.1,s,kp_links h,kp_links next⟩,lk,
    fun x y d => (MatchesAll.same whole s x y d).symm.trans (lk x y d),h.2.1,
    fun sub => miss ⟨z,sub _ _ _ cell⟩⟩

#print axioms kp_complete_datum
#print axioms kp_record
#print axioms kp_start_run
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
