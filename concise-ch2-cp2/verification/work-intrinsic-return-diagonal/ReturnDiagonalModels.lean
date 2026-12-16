import ReturnDiagonalRecord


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

/-- Unconditional positive model. The same evaluation satisfies both
    the single-unit law and the additional two-step condition. -/
theorem dg_example :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X),
      ReturnsAt K e f o ∧ Partners K L e f o ∧ dg_base (Links K) e o ∧
      (∀ a, dg_uniform K a ↔ a=e) ∧ dg_checked K e o ∧ ir_datum (Links K) := by
  obtain ⟨X,K,L,e,f,o,r,partners,strong,_⟩ := mi_example
  obtain ⟨w,full⟩ := cl_exact.mp strong
  exact ⟨X,K,L,e,f,o,r,partners,dg_representation.mpr
    ⟨r.spine.origin,K,fun _ _ => Iff.rfl,w,(dg_uniform_iff r e).mpr rfl⟩,
    dg_uniform_iff r,dg_zero r full,ptl_datum.mp ((ptl_comparison w).mpr strong)⟩

/-- Even with both signed tables, the operator products, all finite
    progressions, and their uniquely calibrated readings, the stronger
    sentence can fail for every choice of marks. -/
theorem dg_gap :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      Partners K L e f o ∧ WholeComparison K ∧ (∃ d, ordered_products r.spine d) ∧
      dg_base (Links K) e o ∧ (∀ a, dg_uniform K a ↔ a=e) ∧
      (∀ A, dg_run K A → Agree K A ∧ CoherentMove Eq (Links K) (Links A) e e K A ∧
        ∃ B, FullReply A B ∧ dg_run K B ∧ Expands A B) ∧
      (∀ n, fold_record K n (dg_base (Links K) e o)) ∧
      ¬ dg_budget K e ∧ ¬ ptl_cells K ∧ ¬ ir_datum (Links K) := by
  obtain ⟨X,K,L,e,f,o,r,du,w,_,_,_,prod,_,cells,_,bad,_⟩ := ptl_gap
  exact ⟨X,K,L,e,f,o,r,du,w,prod,dg_representation.mpr
    ⟨r.spine.origin,K,fun _ _ => Iff.rfl,w,(dg_uniform_iff r e).mpr rfl⟩,
    dg_uniform_iff r,fun _ path => dg_every r path,fun n => (dg_record r n).1,
    fun h => bad ((dg_inverse r).mpr h),cells,bad⟩

#print axioms dg_example
#print axioms dg_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
