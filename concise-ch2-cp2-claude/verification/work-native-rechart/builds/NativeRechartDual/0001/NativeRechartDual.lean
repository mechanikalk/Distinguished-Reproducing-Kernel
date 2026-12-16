import NativeRechartSolution

/-! The row construction enters closed drawings with the original coverage and settlement conditions. Both signs and every supported level carry the report. -/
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

theorem rechart_table : ClosedDrawing K ↔
    ∃ e f i b, let Q := TableEdges K
      SupportedRechart Q e f i ∧ Sweep Q e ∧ Agree K (Dual Q e b) := by
  apply transpose_table.trans
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr (supported_transpose.symm.trans supported_rechart) Iff.rfl

theorem ChartTest.rechart_solution (h : ChartTest Q e f o) (v : RowGraph Q e f o A) :
    let J := ChartVolume Q e f o
    let F := FlagPlane (KernelEdges J) e f
    let k := chart_model h.start
    let p := (direct_dual.mp (k.under k.both.1)).1.1.spine
    Cover F (east p) → Settled F (east p) →
    RechartState J e f o ∧ RowArithmetic Q e f o J A ∧
    ClosedDrawing (Table J (Flag.point (Q:=KernelEdges J) (e:=e) (f:=f))) ∧
    (∃ L, ChartCouple J L e f o ∧
      ClosedDrawing (Table L (Flag.point (Q:=KernelEdges J) (e:=e) (f:=f)))) ∧
    (∀ j, Generator F (east p) j ↔ SupportedRechart F (east p) (north p) j) ∧
    (∀ j, Generator F (east p) j → RechartReport F (east p) (north p) j) := by
  intro J F k p cov s
  have r := rechart_datum.mpr (self_consistent.mp (k.under k.both.1))
  obtain ⟨L,b,c,_⟩ := r.partner
  obtain ⟨j,l,g,_⟩ := (closure_iff.mp c).solution cov s
  exact ⟨r,k.from_graph v,j,⟨_,b,l⟩,
    fun i => (g i).trans (supported_polarTransport.symm.trans supported_rechart),
    fun i t => rechart_report (supported_polarTransport.mpr ((g i).mp t))⟩

theorem rechart_closed (h : ClosedDrawing K) :
    ∃ e f o b, let Q := TableEdges K
      Normalized Q e f o ∧ AreaReplay Q e b K ∧
      (∃ J L, (Agree J K ∨ Agree L K) ∧ Polar.Closure J L e f o ∧
        RechartState J e f o ∧ LocalCharts J e f o) ∧
      (∃ j l, Opposite Q e f j l ∧ j≠l ∧ ∀ x, SupportedRechart Q e f x ↔ x=j ∨ x=l) ∧
      (∀ j, Generator Q e j ↔ SupportedRechart Q e f j) ∧
      (∀ j, Generator Q e j → RechartReport Q e f j) := by
  obtain ⟨e,f,o,b,n,a,⟨J,L,r,c,_⟩,⟨j,l,v,d,t⟩,g,_⟩ := Reproduction.closed_solution h
  have m := fixed_datum.mpr (closure_iff.mp c).1
  have u := fixed_datum.mp m
  refine ⟨e,f,o,b,n,a,⟨J,L,r,c,rechart_datum.mpr u,
      local_charts.mpr (chart_datum.mpr u)⟩,
    ⟨j,l,v,d,fun x => supported_rechart.symm.trans (supported_tableResponse.trans (t x))⟩,
    fun x => (g x).trans (supported_tableResponse.symm.trans supported_rechart),
    fun i h => rechart_report (supported_tableResponse.mpr ((g i).mp h))⟩

#print axioms rechart_table
#print axioms ChartTest.rechart_solution
#print axioms rechart_closed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
