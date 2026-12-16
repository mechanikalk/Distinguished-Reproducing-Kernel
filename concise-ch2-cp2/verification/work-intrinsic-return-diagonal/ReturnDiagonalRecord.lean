import ReturnDiagonalBase
import ReturnDiagonalBudget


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

/-- On every evaluated table, an inverse test characterizes the older, stronger
    datum. It is deliberately absent from the unit calibration theorem. -/
theorem dg_inverse (r : ReturnsAt K e f o) :
    ir_datum (Links K) ↔ dg_budget K e :=
  ptl_datum.symm.trans ((ptl_loop (datum_full r.datum)).trans (dg_budget_iff r).1.symm)

/-- The measured unit, reconstruction, distinction between the two
    requirements, and recording rule are available at each finite depth. -/
theorem dg_record (r : ReturnsAt K e f o) (n : Nat) :
    let R := fold_record K n
    let Q := Links K
    R (dg_base Q e o) ∧ R (∀ a, dg_uniform K a ↔ a=e) ∧
    R (∀ L, dg_run K L → Agree K L ∧ CoherentMove Eq Q (Links L) e e K L ∧
      ∃ B, FullReply L B ∧ dg_run K B ∧ Expands L B) ∧
    R (∀ a z, dg_base Q a z ↔ Origin Q z ∧
      ∃ T, Equivalent Q (Links T) ∧ WholeComparison T ∧ dg_uniform T a) ∧
    R (ir_datum Q ↔ dg_budget K e) ∧ R (∀ k : Nat, ∀ P : Prop, fold_record K k P ↔ P) := by
  intro R Q
  have put := fold_write r n
  have base : dg_base Q e o := dg_representation.mpr
    ⟨r.spine.origin,K,fun _ _ => Iff.rfl,datum_full r.datum,(dg_uniform_iff r e).mpr rfl⟩
  exact ⟨put _ base,put _ (dg_uniform_iff r),put _ (fun _ path => dg_every r path),
    put _ (fun _ _ => dg_representation),put _ (dg_inverse r),(fold_rules r n).1⟩

#print axioms dg_inverse
#print axioms dg_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
