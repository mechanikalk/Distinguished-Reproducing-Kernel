import ReturnFocusDirections
import ReturnFocusPoints
import ReturnFocusMarked
import ReturnFocusShift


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

/-- Point quantifiers only. Q is the sole nonlogical relation.
    Neither motion variables nor iteration appear in this test. -/
def fc_basis (Q : X → X → Prop) (e o : X) :=
  (∀ a b, Radial Q e a → Q a b → Q b a) ∧
    fc_shift Q e o ∧ fc_axis Q e ∧ fc_directions Q e o ∧
    fc_points Q e o ∧ fc_double Q e

theorem fc_unpack (h : fc_basis Q e o) : fc_input Q e o := by
  obtain ⟨s,l,a,t,u,v⟩ := h
  exact ⟨⟨s,fc_shift_read l,a,fc_directions_read t⟩,fc_points_read u,fc_double_read v⟩

theorem fc_iff : fc_basis Q e o ↔ ir_base Q e o ∧ sc_cycle Q e o :=
  ⟨fun h => fc_marked.mp (fc_unpack h),fun ⟨g,c⟩ =>
    ⟨fun a b _ => g.1 a b,fc_shift_of g c,fc_axis_of g c,fc_directions_of g c,
      fc_points_of g c,fc_double_of g c⟩⟩

/-- Erase the marks. The unmarked sentence is still equivalent to
    the full datum and to successful reconstruction of the table. -/
def fc_sentence (Q : X → X → Prop) := ∃ e o, fc_basis Q e o

theorem fc_datum : fc_sentence Q ↔ ir_datum Q :=
  exists_congr fun _ => exists_congr fun _ => fc_iff

theorem fc_rebuild :
    fc_sentence Q ↔ ∃ e, Equivalent Q (Links (dc_rebuild Q e)) ∧ ir_table (dc_rebuild Q e) :=
  fc_datum.trans dc_binary

theorem fc_recover (h : fc_basis Q e o) :
    e≠o ∧ Origin Q o ∧ (∀ x y, Q x y → Q y x) ∧
    rs_input Q e o ∧ (∀ M N, sc_pair Q M N → ge_cross Q e M N) := by
  have inp := fc_unpack h
  have g := (fc_iff.mp h).1
  have res := fc_residual.mp inp
  exact ⟨fc_distinct inp.1,g.2.1,g.1,res,rs_unrestricted res⟩

#print axioms fc_basis
#print axioms fc_unpack
#print axioms fc_iff
#print axioms fc_sentence
#print axioms fc_datum
#print axioms fc_rebuild
#print axioms fc_recover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
