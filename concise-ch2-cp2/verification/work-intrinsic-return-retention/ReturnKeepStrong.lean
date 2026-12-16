import ReturnKeepEvery
import ReturnKeepSecond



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


/-- The stronger return test is independent of which reply or unit
    presents the incidence. -/
theorem kp_cells (w : WholeComparison L) (v : Equivalent Q (Links L)) :
    (Thin Q ∧ ir_datum Q) ↔ ptl_cells L := by
  obtain ⟨e,f,o,r⟩ := comparison_one.mp w
  exact ir_old.symm.trans (sc_previous.trans (sx_binary.trans
    ((br_all r v).trans ((ptl_comparison w).symm.trans (ptl_loop w)))))

/-- Two observations followed by the test of a cell and its reverse.
    The input specifies no arithmetic, kernel, or chosen marks. -/
theorem kp_strong : Thin Q ∧ ir_datum Q ↔
    ∃ e o L A, kp_answer Q e o L ∧ FullReply L A ∧
      Equivalent Q (Links A) ∧ ptl_cells L := by
  constructor
  · rintro ⟨thin,e,o,g,cy⟩
    have base := (dg_distinction.mp ⟨thin,g,cy⟩).1
    obtain ⟨L,A,h,r,v⟩ := kp_twice.mp base
    have w := (kp_every_accepted base h.1).2.1
    exact ⟨e,o,L,A,h,r,v,(kp_cells w (kp_seen h)).mp ⟨thin,e,o,g,cy⟩⟩
  rintro ⟨e,o,L,A,h,r,v,cells⟩
  have w := (kp_every_accepted (kp_again h r v) h.1).2.1
  exact (kp_cells w (kp_seen h)).mpr cells

theorem kp_strong_meter : Thin Q ∧ ir_datum Q ↔
    ∃ e o L, kp_answer Q e o L ∧ (∀ z, ReadS L o o z → z=e) ∧ ptl_cells L := by
  constructor
  · rintro ⟨thin,e,o,g,cy⟩
    obtain ⟨L,h,m⟩ := kp_meter_iff.mp (dg_distinction.mp ⟨thin,g,cy⟩).1
    exact ⟨e,o,L,h,m,(kp_cells (kp_recover h m).2.2 (kp_seen h)).mp ⟨thin,e,o,g,cy⟩⟩
  rintro ⟨e,o,L,h,m,cells⟩
  exact (kp_cells (kp_recover h m).2.2 (kp_seen h)).mpr cells

theorem kp_strong_steps (h : kp_answer Q e o L) (s : FullReply L A)
    (same : Equivalent Q (Links A)) :
    (Thin Q ∧ ir_datum Q) ↔
      ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, cl_larger L S T := by
  have w := (kp_every_accepted (kp_again h s same) h.1).2.1
  exact (kp_cells w (kp_seen h)).trans (ptl_growth w)

#print axioms kp_cells
#print axioms kp_strong
#print axioms kp_strong_meter
#print axioms kp_strong_steps
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
