import ReturnGeoShift
import ReturnGeoBack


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

/-- An unmarked relation. All four tests act on the same relation. -/
def ge_datum (Q : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ ∃ e o, e≠o ∧ ge_shift Q e o ∧ ge_axis Q e o ∧
    ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y ∧ ge_cross Q e D D

theorem ge_marked :
    ((∀ x y, Q x y → Q y x) ∧ e≠o ∧ ge_shift Q e o ∧ ge_axis Q e o ∧
      ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y ∧ ge_cross Q e D D) ↔
    ir_base Q e o ∧ sc_cycle Q e o := by
  constructor
  · rintro ⟨sym,neq,shift,loc,turn⟩
    obtain ⟨sh,test⟩ := (ge_shift_iff sym).mp shift
    have live := rb_shift_live sym sh
    exact ge_contact_solve sym neq sh (ge_local sym live neq loc)
      (ge_turns sym live neq loc turn) test
  rintro ⟨g,c⟩
  obtain ⟨h,neq⟩ := rr_marked.mpr ⟨g,c⟩
  refine ⟨g.1,neq,(ge_shift_iff g.1).mpr ⟨h.2.1,ge_contact_test g⟩,ge_axis_of g c,?_⟩
  intro x
  obtain ⟨y,D,d,xy,al,_⟩ := h.2.2.2 x
  obtain ⟨_,_,_,_,ae,_⟩ := h.2.1
  exact ⟨y,D,⟨d.1,d.2.1,d.2.2.1⟩,xy,al,ge_cross_of g.1 ae d⟩

theorem ge_equiv : ge_datum Q ↔ ir_datum Q := by
  constructor
  · rintro ⟨sym,e,o,tests⟩
    exact ⟨e,o,ge_marked.mp ⟨sym,tests⟩⟩
  rintro ⟨e,o,g,c⟩
  exact ⟨g.1,e,o,(ge_marked.mpr ⟨g,c⟩).2⟩

theorem ge_binary :
    ge_datum Q ↔ ∃ e, Equivalent Q (Links (dc_rebuild Q e)) ∧ ir_table (dc_rebuild Q e) :=
  ge_equiv.trans dc_binary

#print axioms ge_datum
#print axioms ge_marked
#print axioms ge_equiv
#print axioms ge_binary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
