import NativeRechartState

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




structure RechartReport (Q : X → X → Prop) (e f i : X) : Prop where
  prior : TransposeReport Q e f i
  geometry : ∀ (P : X → X → Prop) a b o, ChartSample P a b o →
    (∀ x y q t, RowMeasure P a b o x y q t ↔ Projective.metric P a true x y q t) ∧
    (∀ x y q t, OppositeMeasure P a b o x y q t ↔ Projective.metric P a false x y q t) ∧
    (∀ x y, (∃ q t, OppositeMeasure P a b o x y q t) ↔ FreePair P x y) ∧
    (∀ x y z, FactorTimes P a b o x y z ↔ Times P a b x y z) ∧
    (∀ x y z, FactorPlus P a b o x y z ↔ ShiftAdd P a b o x y z) ∧
    (∀ x, Radial P a x → ¬ Origin P x →
      ∃ y, FactorTimes P a b o x y a ∧ FactorTimes P a b o y x a)
  test : ∀ (P : X → X → Prop) a b o, ChartTest P a b o ↔ Start P a b o
  localTest : ∀ (K : X → X → X → Prop) a b o, LocalCharts K a b o ↔ Datum K a b o
  strip : ∀ (K : X → X → X → Prop) a b o, ChartStrip K a b o →
    RechartState (ChartRecord K a b o) a b o ∧
    ∀ L g j, ChartFixed L a g j → Equivalent (Touches K o) (Touches L j) →
      o=j ∧ Agree (ChartRecord K a b o) L
  signs : ∀ (K L : X → X → X → Prop) a b o, ChartCouple K L a b o ↔ Polar.Closure K L a b o
  live : ∀ K : X → X → X → Prop, LiveReading K ∧ Agree K (RowRebuild K) ↔
    ∃ a b o, RechartState K a b o
  readings : ∀ A : X → X → X → Prop, LiveReading A ∧ RowReturn A ↔
    ∃ a b o, RowArithmetic (Flow.Contact A) a b o (ChartRead A ChartVolume) A
  stable : ∀ K : X → X → X → Prop, Agree (RowRebuild K) (RowRebuild (RowRebuild K))
  unique : ∀ K A : X → X → X → Prop, FromRows K A →
    ∀ L, FromRows L A → Agree L (RowRebuild L) → Agree (RowRebuild K) L
  recover : Sweep Q e → ∀ K o, Origin Q o → Agree K (Dual Q e true) → RechartState K e f o

theorem rechart_report (h : Three Q e f i) : RechartReport Q e f i := by
  have r := transpose_report h
  refine ⟨r,?_,fun _ _ _ _ => chart_test,fun _ _ _ _ => local_charts.trans chart_datum,
    fun _ _ _ _ t => ⟨rechart_datum.mpr (chart_datum.mp t.closed),fun _ _ _ => t.unique_pivot⟩,
    fun _ _ _ _ _ => chart_closure,fun _ => rechart_live,fun _ => row_bootstrap,
    row_idempotent,fun _ _ t _ => row_unique t,fun s K o p k => rechart_full.mpr (r.recover s K o p k)⟩
  intro P a b o t
  refine ⟨rows_projective t,opposite_measure t,opposite_values t,factor_times t,factor_plus t,?_⟩
  intro x rx nx
  obtain ⟨y,_,_,j,k,_⟩ := factor_inverse t rx nx
  exact ⟨y,j,k⟩

#print axioms RechartReport
#print axioms rechart_report
end Concise.NativeIncidenceDiagram.LocalBook.Profile
