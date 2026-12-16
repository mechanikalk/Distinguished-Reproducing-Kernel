import ReturnFocusQuiet
import ReturnFocusTurn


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

/-- Only arrows out of the distinguished direction are read backwards. -/
def fc_local (Q : X → X → Prop) (e o : X) :=
  (∀ a b, Radial Q e a → Q a b → Q b a) ∧
    ge_shift Q e o ∧ fc_axis Q e ∧ fc_turns Q e o

theorem fc_sym (h : fc_local Q e o) : ∀ x y, Q x y → Q y x := by
  intro x y xy
  obtain ⟨a,T,g,xa,ra,_⟩ := h.2.2.2 x
  obtain ⟨b,yb⟩ := g.left y
  exact (g.edge yb xa).mpr (h.1 a b ra ((g.edge xa yb).mp xy))

/-- The marks must differ. The quiet direction witnessed at e
    identifies the quiet row of the shift, while e is active. -/
theorem fc_distinct (h : fc_local Q e o) : e≠o := by
  have sym := fc_sym h
  obtain ⟨sh,test⟩ := (ge_shift_iff sym).mp h.2.1
  obtain ⟨f,_,q,_⟩ := h.2.2.1.1
  have same := (test f).resolve_left fun ⟨a,r,hit⟩ => q a r hit
  have off : sx_quiet Q e o := fun a r hit => q a r ((same a r).mpr hit)
  exact fun eq => ge_contact_active sym sh (eq.symm ▸ off)

theorem fc_local_of (g : ir_base Q e o) (c : sc_cycle Q e o) : fc_local Q e o :=
  ⟨fun a b _ => g.1 a b,(rs_restrict g c).2.2.1,fc_axis_of g c,fc_turns_of g c⟩

theorem fc_prepare (h : fc_local Q e o) :
    Origin Q o ∧ ¬ Origin Q e ∧ ct_axis Q e o ∧ sx_step Q e o ∧
    (∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y) ∧
    ∀ x, (∃ t, Radial Q e t ∧ Q x t) ∨ sx_quiet Q e x := by
  have sym := fc_sym h
  have neq := fc_distinct h
  obtain ⟨_,shift,ax,t⟩ := h
  obtain ⟨sh,test⟩ := (ge_shift_iff sym).mp shift
  have ne := rb_shift_live sym sh
  have loc := fc_names sym ne ax (fc_cover t)
  have zero := rs_zero sym neq sh loc (fc_orient t) test
  have turn := fc_probes sym zero ne loc t
  exact ⟨zero,ne,loc,rb_shift_step sym zero sh turn (rs_orbit sym zero ne loc),
    turn,fun x => (test x).imp id (fun same t rt v => zero t ((same t rt).mp v))⟩

theorem fc_rotations (sym : ∀ x y, Q x y → Q y x)
    (t : ∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y) :
    ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y := by
  intro x
  obtain ⟨y,D,d,xy,al⟩ := t x
  exact ⟨y,D,⟨d.1,d.2.1,fun a b => rb_turn_edge sym d a b⟩,xy,al⟩

#print axioms fc_local
#print axioms fc_sym
#print axioms fc_distinct
#print axioms fc_local_of
#print axioms fc_prepare
#print axioms fc_rotations
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
