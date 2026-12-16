import ReturnFibreInvariant
import ReturnFibreMatch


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

/-- The calibration, progress and normalization tests can be recorded
    on every returning chart, including those that miss a maximum. -/
theorem fr_record (r : ReturnsAt K e f o) (n : Nat) :
    let R := fold_record K n
    let Q := Links K
    R (ReturnsAt K e f o ∧ IntrinsicChart K e f o ∧ PointLogic K) ∧
    R (∀ a, dg_uniform K a ↔ a=e) ∧
    R (fr_progress K e f o ↔ ∃ i j, Adjoint Q e f i j ∧ Plus Q e f i j o ∧ ¬ Origin Q i) ∧
    R ((∃ d, ordered_products r.spine d) ↔ ∃ i j c x y, Adjoint Q e f i j ∧
      Plus Q e f i j o ∧ Times Q e f i j c ∧ Projective.form Q e true x x c ∧
      x≠o ∧ fr_peak K e f o x y) ∧
    R (ir_datum Q ↔ fr_progress K e f o ∧ ∀ x, x≠o → ∃ y, fr_peak K e f o x y) ∧
    R (ir_datum Q ↔ ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, fr_next K e f o S T) ∧
    R (∀ k : Nat, ∀ P : Prop, fold_record K k P ↔ P) := by
  intro R Q
  obtain ⟨first,unit,_,_,_,rules⟩ := ca_record r n
  have put := fold_write r n
  exact ⟨first,unit,put _ (fr_skew r),put _ (fr_normal r),put _ (fr_decompose r),
    put _ (fr_next_iff r),rules⟩

/-- Given the original table datum, the same record contains the
    chart, progress, attainment and simultaneous extension statements. -/
theorem fr_solution (h : Thin (Links K) ∧ ir_table K) :
    ∃ e f o, ∀ n, fold_record K n
      (ReturnsAt K e f o ∧ Partners K (Dual (Links K) e false) e f o ∧
       IntrinsicChart K e f o ∧ PointLogic K ∧ ir_datum (Links K) ∧
       fr_progress K e f o ∧ (∀ x, x≠o → ∃ y, fr_peak K e f o x y) ∧
       (∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, fr_next K e f o S T) ∧
       (∀ k : Nat, ∀ P : Prop, fold_record K k P ↔ P)) := by
  obtain ⟨w,c⟩ := ca_table.mp h
  obtain ⟨e,f,o,r⟩ := comparison_one.mp w
  have g := (ca_datum r).mpr c
  obtain ⟨progress,attain⟩ := (fr_decompose r).mp g
  exact ⟨e,f,o,fun n => fold_write r n _ ⟨r,nx_partner r,r.source.intrinsic_chart,
    r.source.point_logic,g,progress,attain,(fr_next_iff r).mp g,ir_fold h.2⟩⟩

#print axioms fr_record
#print axioms fr_solution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
