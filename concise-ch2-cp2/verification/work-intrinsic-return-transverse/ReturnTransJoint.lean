import ReturnTransGlobal
import ReturnTransOrigin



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


/-- One occupied transverse comparison. The radial targets are tested
    by simultaneous returning walks. Silence of the starting point is derived. -/
def tr_joint (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ tr_mark Q e o M ∧ tr_step Q e o M ∧
    ge_axis Q e o ∧
    ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y ∧ ge_cross Q e D D

/-- Recover silence, the contact decisions, every transverse slide
    and the older displacement at the very same marks. -/
theorem tr_restore (h : tr_joint Q e o M) :
    Origin Q o ∧ sx_step Q e o ∧ ge_shift Q e o ∧
    ∀ k, ¬ Origin Q k → sx_quiet Q e k → Slide Q k M := by
  obtain ⟨sym,mark,step,loc,actions⟩ := h
  obtain ⟨ne,neq,_⟩ := tr_active sym step mark
  have zero := tr_origin sym step mark fun _ r => (ge_target ne loc r).imp id And.left
  have law := ge_local sym ne neq loc
  have ax := rb_orbit sym zero ne law
  have turn : ∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y := by
    intro x
    obtain ⟨y,D,d,xy,ey,c⟩ := actions x
    exact ⟨y,D,ge_turn sym ne neq loc d c,xy,ey⟩
  have ret := rb_return zero ne law
  exact ⟨zero,tr_previous sym zero step turn ax ret,tr_geometric sym zero step turn ax ret,
    fun _ => tr_all sym zero step turn ax ret⟩

theorem tr_recover (h : tr_joint Q e o M) : ir_base Q e o ∧ sc_cycle Q e o := by
  obtain ⟨_,_,shift,_⟩ := tr_restore h
  obtain ⟨sym,mark,step,loc,turn⟩ := h
  exact ge_marked.mp ⟨sym,(tr_active sym step mark).2.1,shift,loc,turn⟩

theorem tr_joint_of (g : ir_base Q e o) (c : sc_cycle Q e o) :
    ∃ M, tr_joint Q e o M := by
  have zero := g.2.1
  have ne := sc_live g.1 g.2.2.1
  have ax := rb_orbit g.1 zero ne (rb_local_of g c)
  obtain ⟨M,step⟩ := tr_extract g ax (ir_shorten g c).1
  obtain ⟨sym,_,_,loc,turn⟩ := ge_marked.mpr ⟨g,c⟩
  exact ⟨M,sym,⟨zero_axis zero,rb_clean g c e,tr_calibrate zero step⟩,step,loc,turn⟩

theorem tr_joint_iff : (∃ M, tr_joint Q e o M) ↔ ir_base Q e o ∧ sc_cycle Q e o :=
  ⟨fun ⟨_,h⟩ => tr_recover h,fun ⟨g,c⟩ => tr_joint_of g c⟩

theorem tr_binary : (∃ e o M, tr_joint Q e o M) ↔ ir_datum Q := by
  constructor
  · rintro ⟨e,o,M,h⟩
    exact ⟨e,o,tr_recover h⟩
  rintro ⟨e,o,g,c⟩
  exact ⟨e,o,tr_joint_of g c⟩

#print axioms tr_joint
#print axioms tr_restore
#print axioms tr_recover
#print axioms tr_joint_of
#print axioms tr_joint_iff
#print axioms tr_binary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
