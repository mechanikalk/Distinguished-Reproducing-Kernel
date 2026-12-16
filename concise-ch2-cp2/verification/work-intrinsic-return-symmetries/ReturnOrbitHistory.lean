import ReturnOrbitDiagonal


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

variable {L : X → X → X → Prop} {put : Nat → X}

/-- Forget the tables throughout the growth test. Even coverage of
    the initial orbit suffices. No enumeration is needed here. -/
theorem ro_history (r : ReturnsAt K e f o)
    (A : Nat → X → Prop) (init : ∀ x, A 0 x ↔ x=e)
    (grow : ∀ n x, A n x → A (n+1) x)
    (keep : ∀ n, ro_keep (Links K) (A n) (A (n+1)))
    (cover : ∀ M N, sc_pair (Links K) M N → ∀ x, M e x → ∃ n, A n x) :
    cl_datum K :=
  cl_exact.mpr ⟨datum_full r.datum,ro_test r (ro_propagate A init grow keep cover)⟩

/-- A presentation is used only to schedule one sequence of finite
    batches covering the entire state. -/
theorem ro_run (du : Partners K L e f o) (idx : X → Nat) (back : ∀ x, put (idx x)=x)
    (law : ro_law (Links K)) :
    ∃ A : Nat → X → Prop, (∀ x, A 0 x ↔ x=e) ∧
      (∀ S : X → Prop, Batch S → ∃ m, ∀ n, m ≤ n → ∀ x, S x → A n x) ∧
      ∀ n, Batch (A n) ∧ cl_larger K (A n) (A (n+1)) ∧ nx_stage K L (A n) (A (n+1)) ∧
        ro_keep (Links K) (A n) (A (n+1)) := by
  have h := (nx_full du).mpr (ro_full (datum_returns_at du.1) law)
  obtain ⟨A,start,cover,grow⟩ := nx_run du h idx back (Release.single e) ⟨_,rfl⟩
  refine ⟨A,?_,fun _ h => nx_inf_capture A cover (fun n => (grow n).2.1) h,
    fun n => ⟨(grow n).1,(grow n).2.1,(grow n).2.2,ro_any law _ _⟩⟩
  rw [start]
  exact fun x => Iff.rfl

theorem ro_fold (r : ReturnsAt K e f o) (n : Nat) :
    let R := fold_record K n
    cl_datum K ↔ R (ro_diagonal K e) ∧ R (ro_law (Links K)) ∧
      R (ro_diagonal K e ↔ ro_law (Links K)) ∧
      R (cl_datum K ↔ WholeComparison K ∧ ro_law (Links K)) ∧
      R (∀ k : Nat, ∀ P : Prop, fold_record K k P ↔ P) := by
  intro R
  constructor
  · intro d
    have law := (ro_exact.mp d).2
    have put := fold_write r n
    exact ⟨put _ ((ro_joint r).mpr law),put _ law,put _ (ro_joint r),
      put _ ro_exact,(fold_rules r n).1⟩
  intro h
  exact ro_exact.mpr ⟨datum_full r.datum,fold_read n _ h.2.1⟩

#print axioms ro_history
#print axioms ro_run
#print axioms ro_fold
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
