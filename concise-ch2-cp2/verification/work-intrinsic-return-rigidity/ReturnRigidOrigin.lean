import ReturnRigidMixed
import ReturnRigidUniform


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

/-- No stationary reference survives distinct names. The argument
    needs neither decidability of loops nor a scalar chart. -/
theorem rr_reference (h : rb_constraints Q e o) (neq : e≠o) : ¬ rb_still Q e := by
  intro fixed
  have no : ¬ Q e e := fun ee =>
    rr_mixed h neq fixed ee (rr_uniform h neq fixed ee)
  exact neq (rb_still_only h.1 no h.2.1 h.2.2.1 fixed)

theorem rr_moves (h : rb_constraints Q e o) (neq : e≠o) : ¬ ∀ x, rb_still Q x :=
  fun all => rr_reference h neq (all e)

theorem rr_origin (h : rb_constraints Q e o) (neq : e≠o) :
    Origin Q o ∧ ∀ x, rb_still Q x ↔ x=o :=
  ⟨rb_zero h (rr_moves h neq),rb_unique_still h (rr_moves h neq)⟩

theorem rr_previous (h : rb_constraints Q e o) (neq : e≠o) :
    ir_base Q e o ∧ sc_cycle Q e o :=
  rb_at_origin h (rr_origin h neq).1

/-- Distinct marks and the four incidence tests are equivalent to
    the full marked return. -/
theorem rr_marked :
    rb_constraints Q e o ∧ e≠o ↔ ir_base Q e o ∧ sc_cycle Q e o := by
  constructor
  · exact fun a => rr_previous a.1 a.2
  rintro ⟨g,c⟩
  exact ⟨rb_conditions g c,fun eq => sc_live g.1 g.2.2.1 (eq.symm ▸ g.2.1)⟩

#print axioms rr_reference
#print axioms rr_moves
#print axioms rr_origin
#print axioms rr_previous
#print axioms rr_marked
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
