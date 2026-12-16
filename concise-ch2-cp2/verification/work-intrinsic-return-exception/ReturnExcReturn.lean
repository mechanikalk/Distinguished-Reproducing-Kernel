import ReturnExcIsolation
import ReturnExcLayer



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


/-- The exceptional point is named only as the allowed omission of a
    returning walk and as the displacement input. -/
def ex_joint (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ tr_step Q e o M ∧ ge_axis Q e o ∧
  (∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y ∧ ge_cross Q e D D)

theorem ex_projections (h : ex_joint Q e o M) :
    Origin Q o ∧ (∀ x, (Origin Q x ↔ x=o) ∧ (x=o ∨ ∃ t, Q x t)) ∧
    (∀ x, rb_still Q x ↔ x=o) ∧ e≠o ∧ (¬ ∃ P R, sc_pair Q P R ∧ P e o) ∧
    ∃ a, M a o ∧ Q a e := by
  obtain ⟨sym,step,loc,actions⟩ := h
  have m := ex_shift_of step
  have ax := ex_angular_of sym step loc
  have turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y := by
    intro x
    obtain ⟨y,D,d,xy,a,_⟩ := actions x
    exact ⟨y,D,d,xy,a⟩
  have reach := fun a (r : Radial Q e a) => ct_partner ax r
  have zero := ex_origin sym m ax.1 reach turn
  obtain ⟨neq,_,lost,_⟩ := ex_exception sym m ax.1 reach turn
  exact ⟨zero,ex_classify sym m ax.1 reach turn,ex_stationary sym m ax.1 reach turn,
    neq,lost,tr_calibrate zero step⟩

theorem ex_reconstruct (h : ex_joint Q e o M) : ir_base Q e o ∧ sc_cycle Q e o := by
  obtain ⟨zero,_,_,neq,_⟩ := ex_projections h
  obtain ⟨sym,step,loc,actions⟩ := h
  have ne := tr_live sym zero step
  have ax := rb_orbit sym zero ne (ge_local sym ne neq loc)
  have turn : ∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y := by
    intro x
    obtain ⟨y,D,d,xy,a,c⟩ := actions x
    exact ⟨y,D,ge_turn sym ne neq loc d c,xy,a⟩
  have shift := tr_geometric sym zero step turn ax (ex_angular_of sym step loc).1
  exact ge_marked.mp ⟨sym,neq,shift,loc,actions⟩

/-- Return all three discarded clauses at the same names and with
    the original displacement. -/
theorem ex_calibration (h : ex_joint Q e o M) : tr_mark Q e o M := by
  obtain ⟨zero,_,_,_,_,pre⟩ := ex_projections h
  obtain ⟨g,c⟩ := ex_reconstruct h
  exact ⟨zero_axis zero,rb_clean g c e,pre⟩

theorem ex_exact : ex_joint Q e o M ↔ tr_joint Q e o M :=
  ⟨fun h => ⟨h.1,ex_calibration h,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

theorem ex_marked : (∃ M, ex_joint Q e o M) ↔ ir_base Q e o ∧ sc_cycle Q e o :=
  (exists_congr fun _ => ex_exact).trans tr_joint_iff

theorem ex_unmarked : (∃ e o M, ex_joint Q e o M) ↔
    ∃ e, Equivalent Q (Links (dc_rebuild Q e)) ∧ ir_table (dc_rebuild Q e) :=
  (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => ex_exact).trans tr_unmarked

#print axioms ex_joint
#print axioms ex_projections
#print axioms ex_reconstruct
#print axioms ex_calibration
#print axioms ex_exact
#print axioms ex_marked
#print axioms ex_unmarked
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
