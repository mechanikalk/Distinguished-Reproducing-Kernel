import ReturnContactTurn
import ReturnContactChart
import ReturnContactEven
import ReturnContactConverse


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

/-- One shift, local meetings, and a crossed incidence for each turn.
    A meeting carries its own return stage. -/
def ct_input (Q : X → X → Prop) (e o : X) :=
  (∀ x y, Q x y → Q y x) ∧ e≠o ∧ ge_shift Q e o ∧ ct_paths Q e o ∧
    ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y ∧ ge_cross Q e D D

theorem ct_marked : ct_input Q e o ↔ ir_base Q e o ∧ sc_cycle Q e o := by
  constructor
  · rintro ⟨sym,neq,shift,h,rot⟩
    obtain ⟨sh,test⟩ := (ge_shift_iff sym).mp shift
    have ne := rb_shift_live sym sh
    have loc := ct_first sym ne neq h
    obtain ⟨zero,turn,resolve⟩ := ct_start sym neq sh loc (ct_turns sym ne neq loc rot) test
    have read := ct_read sym ne zero h
    have ax := sc_run_axis sym (sx_graph sym zero ne) zero ne (sc_first Q e) read
    have step := rb_shift_step sym zero sh turn ax
    obtain ⟨Y,R,G,E,F,O,d,sep,pin,de,dz,st⟩ :=
      ct_chart sym zero ne step turn resolve loc.1 read
    have sample := ex_lift_sample d (ct_halves sym ne zero step h)
    exact ir_iff.mpr ⟨pin,Y,R,G,E,F,O,d,sep,de,dz,st,(ex_chart st).mp sample⟩
  rintro ⟨g,c⟩
  obtain ⟨sym,neq,shift,_,rot⟩ := ge_marked.mpr ⟨g,c⟩
  exact ⟨sym,neq,shift,ct_local g c,rot⟩

/-- The common two-step law, including exact endpoints in every frame. -/
theorem ct_global (h : ct_input Q e o) :
    ir_base Q e o ∧ ex_readout Q e o (fun D => Chain D D) ∧
    (∀ x, sx_next Q (sx_quiet Q e) x ↔ Aligned Q e x) ∧ ex_sync Q e o := by
  obtain ⟨g,c⟩ := ct_marked.mp h
  exact ⟨g,ex_replay g c,ir_angular g c,(ex_sync_iff g).mpr c⟩

theorem ct_binary :
    (∃ e o, ct_input Q e o) ↔ ∃ e, Equivalent Q (Links (dc_rebuild Q e)) ∧ ir_table (dc_rebuild Q e) := by
  refine Iff.trans (b := ir_datum Q) ?_ dc_binary
  exact exists_congr fun _ => exists_congr fun _ => ct_marked

#print axioms ct_input
#print axioms ct_marked
#print axioms ct_global
#print axioms ct_binary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
