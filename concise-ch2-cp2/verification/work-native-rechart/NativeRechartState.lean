import NativeRechartBootstrap

/-! Reproduction of the contact geometry, both kernel labels and the operations. One common measurement suffices for uniqueness among fixed tables. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

structure RechartState (K : X → X → X → Prop) (e f o : X) : Prop where
  prior : TransposeState K e f o
  localTest : LocalCharts K e f o
  live : LiveReading K
  exact : Agree K (RowRebuild K)
  law : ChartCocycle (Touches K o) e f o K
  partner : ∃ L, ChartCouple K L e f o ∧ Polar.Closure K L e f o ∧
    Agree (Successor (Touches K o) e f o L) K
  results : ChartResults (Touches K o) e f o K
  quadrance : FromRows K (RowQuadrance (Touches K o) e f o)
  spread : FromRows K (RowSpread (Touches K o) e f o)
  distinct : ¬ Agree (RowQuadrance (Touches K o) e f o) (RowSpread (Touches K o) e f o)
  exactly : ∀ A, FromRows K A ↔ RowGraph (Touches K o) e f o A
  either : ∀ A, FromRows K A → RowArithmetic (Touches K o) e f o K A
  unique : ∀ A L, FromRows K A → FromRows L A → Agree L (RowRebuild L) → Agree K L

theorem rechart_full : RechartState K e f o ↔ TransposeState K e f o := by
  refine ⟨fun r => r.prior,fun s => ?_⟩
  have w := chart_fixed.mpr s.test
  have v := w.strip.test
  have g := row_fixed.mpr (chart_exact.mpr s.exact)
  have b : ChartCouple K (Predecessor (Touches K o) e f o K) e f o :=
    ⟨local_charts.mpr w,fun _ _ _ => Iff.rfl⟩
  have u (A) : FromRows K A ↔ RowGraph (Touches K o) e f o A :=
    from_rows.trans (chart_projects.trans ((s.exactly A).trans (row_graph v.1).symm))
  exact ⟨s,local_charts.mpr w,s.live,g,w.cocycle,⟨_,b,chart_closure.mp b,b.reverses⟩,
    w.model.chart_fold,(u _).mpr (.inl fun _ _ _ => Iff.rfl),
    (u _).mpr (.inr fun _ _ _ => Iff.rfl),(both_rows v).2.2,u,
    fun A h => w.model.from_graph ((u A).mp h),
    fun _ _ a d t x y z => (g x y z).trans (row_unique a d t x y z)⟩

theorem rechart_live : LiveReading K ∧ Agree K (RowRebuild K) ↔ ∃ e f o, RechartState K e f o :=
  (and_congr Iff.rfl (row_fixed.trans chart_exact)).trans
    (transpose_live.trans (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      rechart_full.symm))

theorem rechart_datum : RechartState K e f o ↔ Datum K e f o :=
  rechart_full.trans (transpose_bootstrap.symm.trans symmetry_datum)

theorem row_solution (v : FromRows K A) :
    ∃ e f o, RechartState (RowRebuild K) e f o ∧
      RowArithmetic (Touches (RowRebuild K) o) e f o (RowRebuild K) A := by
  obtain ⟨x,y,z,k⟩ := rechart_used.mpr ⟨_,from_rows.mp v⟩
  obtain ⟨_,_,_,r⟩ := rechart_live.mp
    ⟨⟨_,_,_,(row_rebuild _ x y z).mpr k⟩,row_idempotent K⟩
  exact ⟨_,_,_,r,r.either A (row_readings.mp v)⟩

#print axioms RechartState
#print axioms rechart_full
#print axioms rechart_live
#print axioms rechart_datum
#print axioms row_solution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
