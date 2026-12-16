import ReturnCalTest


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

/-- A finite test on two points characterizes extension past every
    finite history, including histories that already contain the endpoint. -/
theorem ca_extend (r : ReturnsAt K e f o) :
    ca_sentence K ↔ ∀ x, x≠o → ∀ S : X → Prop, Batch S →
      ∃ y t, ca_leg K o x y t ∧ ∀ z, S z → ¬ SameRow (Links K) y z := by
  refine ⟨fun h _ nx _ fs => ca_any r (ca_force r h) (fun ox => nx (r.spine.pin ox)) fs,?_⟩
  intro h
  apply (ca_test r).mpr
  intro x a b nx
  obtain ⟨y,t,leg,fresh⟩ := h x nx _ (Release.insert b (Release.single a))
  exact ⟨_,_,leg,fun ya => fresh y (.inl ya) (fun _ => Iff.rfl),
    fun yb => fresh y (.inr yb) (fun _ => Iff.rfl)⟩

theorem ca_iff (r : ReturnsAt K e f o) : ca_sentence K ↔ cl_full K :=
  ⟨ca_force r,fun h => (ca_extend r).mpr fun _ nx _ fs =>
    ca_any r h (fun ox => nx (r.spine.pin ox)) fs⟩

/-- The unmarked compact test recovers exactly the earlier datum. -/
theorem ca_table : Thin (Links K) ∧ ir_table K ↔ WholeComparison K ∧ ca_sentence K := by
  apply ir_table_iff.symm.trans
  apply cl_exact.trans
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨_,_,_,r⟩ := comparison_one.mp w
    exact ⟨w,(ca_iff r).mpr h⟩
  rintro ⟨w,h⟩
  obtain ⟨_,_,_,r⟩ := comparison_one.mp w
  exact ⟨w,ca_force r h⟩

theorem ca_datum (r : ReturnsAt K e f o) :
    ir_datum (Links K) ↔ ca_sentence K := by
  have w := datum_full r.datum
  exact ptl_datum.symm.trans ((ptl_comparison w).trans
    (ir_table_iff.trans (ca_table.trans ⟨And.right,fun h => ⟨w,h⟩⟩)))

/-- Apply the test on the table evaluated from Q itself. The same unit
    and origin are retained in both directions. -/
theorem ca_marked :
    Thin Q ∧ ir_base Q e o ∧ sc_cycle Q e o ↔
      dg_base Q e o ∧ ca_sentence (Dual Q e true) := by
  apply dg_distinction.trans
  constructor
  · rintro ⟨base,rep⟩
    obtain ⟨f,st⟩ := dg_start.mp base
    obtain ⟨r,s,_⟩ := sx_dual st
    exact ⟨base,(ca_iff r).mpr ((cl_iff r).mpr
      ((rl_history r).mp ((bn_move_round s e o).mp (sc_round st rep))))⟩
  rintro ⟨base,h⟩
  obtain ⟨f,st⟩ := dg_start.mp base
  obtain ⟨r,s,_⟩ := sx_dual st
  exact ⟨base,sc_repeat_of st ((bn_move_round s e o).mpr
    ((rl_history r).mpr ((cl_iff r).mp (ca_force r h))))⟩

#print axioms ca_extend
#print axioms ca_iff
#print axioms ca_table
#print axioms ca_datum
#print axioms ca_marked
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
