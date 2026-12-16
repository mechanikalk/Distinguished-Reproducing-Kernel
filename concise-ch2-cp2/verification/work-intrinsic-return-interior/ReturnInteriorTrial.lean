import ReturnInteriorStep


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


variable {L : X → X → X → Prop}
variable {s n g : X}

/-- The seed procedure is unchanged. The observation asks only for
    inhabited incidence and a finite successor for each three points.
    No lower bound on growth or unit reading occurs in this test. -/
def it_test (Q : X → X → Prop) (e f o : X) :=
  let K := fj_eval Q e f o
  Trial (kp_seed Q e o) e f o ∧ Equivalent Q (Links K) ∧
    (∃ x y, Q x y) ∧ ∀ x y, ∃ T, Batch T ∧
      it_step K (it_below K e) (fun z => (z=e ∨ z=x) ∨ z=y) T

theorem it_cell (g : it_test Q e f o) : fj_cell Q e o (fj_eval Q e f o) := by
  obtain ⟨w,eq,edge,grow⟩ := g
  obtain ⟨T,ft,keep,_⟩ := grow o o
  refine ⟨edge,⟨f,w,rfl⟩,eq,o,T,ft,?_⟩
  intro z oz
  exact ⟨z,keep z (.inr ⟨o,o,.inr rfl,.inr rfl,oz⟩),fun _ => Iff.rfl⟩

theorem it_answer (h : fj_cell Q e o K) :
    ∃ f, ReturnsAt K e f o ∧ (fj_datum Q ↔ cl_full K) ∧ (fj_twice Q e o ↔ cl_full K) := by
  obtain ⟨k,_,w,_⟩ := fj_answers h
  obtain ⟨f,r⟩ := fj_witness k w
  have eq := (fj_gap h).1.trans (cl_star_iff r r.spine.unit)
  exact ⟨f,r,eq,(fj_repeat h).1.symm.trans eq⟩

/-- The previous growth test and the interior experiment are
    equivalent at the very same trial, before forgetting the marks. -/
theorem it_trial : it_test Q e f o ↔ fj_test Q e f o := by
  constructor
  · intro h
    obtain ⟨_,r,_,eq⟩ := it_answer (it_cell h)
    have full := (it_steps_iff r r.spine.unit (Range.reflexive r e)).mp h.2.2.2
    exact ⟨h.1,h.2.1,(fj_repeat (it_cell h)).2.2.2.mp (eq.mpr full)⟩
  intro h
  have keep := (fj_accept (L:=fj_eval Q e f o)).mpr ⟨f,h,rfl⟩
  have cell := (fj_star_iff.mp keep).1
  obtain ⟨_,r,_,_⟩ := it_answer cell
  exact ⟨h.1,h.2.1,cell.1,(it_steps_iff r r.spine.unit (Range.reflexive r e)).mpr
    ((cl_finite_iff r).mpr keep.2.2)⟩

/-- One successful trial recovers every earlier comparison. No
    assignment of storage rows is part of the hypothesis. -/
theorem it_growth (h : it_test Q e f o) :
    let K := fj_eval Q e f o
    fj_datum Q ∧ fj_twice Q e o ∧ WholeComparison K ∧
      (∀ a, dg_uniform K a ↔ a=e) ∧ it_copy K ∧
      (∀ x y, ∃ z, K x y z ∧ ∀ t, K x y t → t=z) ∧
      (∀ S : X → Prop, Batch S → (∃ x, S x) →
        ∃ T, cl_larger K S T ∧ ∀ b, it_step K (it_below K b) S T) ∧
      Agree K (Dual Q e true) ∧ Agree (sh_table K) (Dual Q e false) := by
  obtain ⟨_,r,eq,two⟩ := it_answer (it_cell h)
  obtain ⟨_,_,w,un,pos,neg⟩ := fj_answers (it_cell h)
  have full := (it_steps_iff r r.spine.unit (Range.reflexive r e)).mp h.2.2.2
  refine ⟨eq.mpr full,two.mpr full,w,un,(it_copy_iff r).mpr full,?_,
    fun _ fs live => it_extend r full fs live,pos,neg⟩
  intro x y
  obtain ⟨z,xy⟩ := Escape.table_value r x y
  exact ⟨z,xy,fun _ cell => datum_functional r.datum _ _ _ _ cell xy⟩

#print axioms it_test
#print axioms it_cell
#print axioms it_answer
#print axioms it_trial
#print axioms it_growth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
