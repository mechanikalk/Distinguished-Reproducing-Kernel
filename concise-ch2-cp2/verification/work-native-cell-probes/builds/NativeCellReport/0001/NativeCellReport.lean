import NativeCellReturn

/-! The solution carries its incidence reconstruction and arithmetic laws. Each implication keeps its hypotheses. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed Direction
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

open Generation Continuity AreaLaw OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open OrbitPlane.Polar.Reproduction.Paired
open OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance

open OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational

open OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection
open OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State


structure CellReport (Q : X → X → Prop) (e f i : X) : Prop where
  prior : ShearReport Q e f i
  generated : ∀ a k o, OriginTest Q a k o ↔ CellState Q a k o (Recorded Q a k)
  probes : ∀ a k o K, ExtendsCells Q a k o K ↔ CellLaws Q a k o K
  boundary : ∀ a k o, OriginTest Q a k o →
    ∃ K, Subtable (Recorded Q a k) K ∧ Equivalent Q (KernelEdges K) ∧ PivotTest Q a K ∧
      ¬ CrossTest Q a k K ∧ ¬ TestsItself K a k o
  repeated : HasOriginTest Q ↔ ∀ P, ColumnSteps Q P → Equivalent Q P ∧ HasOriginTest P ∧
    ∀ a k o K, ExtendsCells Q a k o K → CellState P a k o K
  table : ∀ (K : X → X → X → Prop) a k o, TestsItself K a k o ↔ CellState (KernelEdges K) a k o K
  datum : ∀ (K : X → X → X → Prop) a k o, TestsItself K a k o ↔ Datum K a k o
  functional : ∀ (k : X → X → X) a b o, FunctionTest k a b o ↔
    ColumnState (KernelEdges (GraphOf k)) a b o (GraphOf k)
  recover : Sweep Q e → ∀ K o, Origin Q o → Agree K (Dual Q e true) →
    CellState (KernelEdges K) e f o K

theorem cell_report (h : Three Q e f i) : CellReport Q e f i := by
  have r := shear_report h
  refine ⟨r,fun _ _ _ => cell_from_origin,fun _ _ _ _ => cross_cells,
    fun _ _ _ => failure_at_one,cell_repeat,fun _ _ _ _ => cell_bootstrap,
    fun _ _ _ _ => tests_datum,fun _ _ _ _ => function_state,?_⟩
  intro s K o ho k
  exact cell_bootstrap.mp (tests_state.mpr (r.recover s K o ho k).1)

#print axioms CellReport
#print axioms cell_report
end Concise.NativeIncidenceDiagram.LocalBook.Profile
