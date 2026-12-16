import ReturnShiftDual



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


/-- A compact whole comparison has a unique partner. Neither marks nor
    a product test occur on the right. -/
theorem sh_unmarked : (∃ e f o, Partners K L e f o) ↔
    WholeComparison K ∧ Agree L (sh_table K) := by
  constructor
  · rintro ⟨e,f,o,du⟩
    exact ⟨datum_full du.1,(sh_choose (datum_returns_at du.1)).mp du⟩
  rintro ⟨w,g⟩
  obtain ⟨e,f,o,r⟩ := comparison_one.mp w
  exact ⟨e,f,o,(sh_choose r).mpr g⟩

/-- Either order, with a single compact comparison test. -/
theorem sh_both_orders :
    ((∃ e f o, Partners K L e f o) ∨ ∃ e f o, Partners L K e f o) ↔
      (WholeComparison K ∨ WholeComparison L) ∧
      Agree (sh_table K) L ∧ Agree (sh_table L) K := by
  constructor
  · rintro (⟨e,f,o,du⟩ | ⟨e,f,o,du⟩)
    · have h := sh_unmarked.mp ⟨_,_,_,du⟩
      exact ⟨.inl h.1,fun x y z => (h.2 x y z).symm,sh_reverse du⟩
    have h := sh_unmarked.mp ⟨_,_,_,du⟩
    exact ⟨.inr h.1,sh_reverse du,fun x y z => (h.2 x y z).symm⟩
  rintro ⟨(w|w),g,h⟩
  · exact .inl (sh_unmarked.mpr ⟨w,fun x y z => (g x y z).symm⟩)
  exact .inr (sh_unmarked.mpr ⟨w,fun x y z => (h x y z).symm⟩)

theorem sh_read_sign (du : Partners K L e f o) :
    (¬ ∃ x, KernelEdges K x x) ∧ (∃ x, KernelEdges L x x) ∧ ¬ WholeComparison L := by
  obtain ⟨p,anc,ab,g,h⟩ := partners_iff.mp du
  have loop := (kc_loop p anc ab h).mpr rfl
  refine ⟨fun ex => Bool.noConfusion ((kc_loop p anc ab g).mp ex),loop,?_⟩
  intro w
  obtain ⟨_,_,_,r⟩ := comparison_one.mp w
  obtain ⟨s,a,b,d⟩ := datum_iff.mp r.datum
  exact Bool.noConfusion ((kc_loop s a b d).mp loop)

#print axioms sh_unmarked
#print axioms sh_both_orders
#print axioms sh_read_sign
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
