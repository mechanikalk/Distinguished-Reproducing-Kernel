import NativeContactLevels

/-! A bounded row on the returned table suffices to carry both sign drawings under the existing coverage and settlement hypotheses. -/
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

theorem one_table : ClosedDrawing K ↔
    ∃ e f i b, let Q := TableEdges K
      SupportedOne Q e f i ∧ Sweep Q e ∧ Agree K (Dual Q e b) := by
  apply factors_table.trans
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr (supported_factors.symm.trans supported_one) Iff.rfl

theorem AdmitsLift.one_solution (h : AdmitsLift K e f o) (m : RowBound (Regrow K) b j)
    (v : RowGraph (Touches K o) e f o A) :
    let J := Regrow K
    let F := FlagPlane (KernelEdges J) e f
    let k := h.completed m
    let p := (direct_dual.mp (k.under k.both.1)).1.1.spine
    Cover F (east p) → Settled F (east p) →
    OneState J e f o ∧ OneArithmetic A (Touches K o) e f o ∧
    MeasuredArithmetic (Touches K o) e f o J A ∧
    ClosedDrawing (Table J (Flag.point (Q:=KernelEdges J) (e:=e) (f:=f))) ∧
    (∃ L, ChartCouple J L e f o ∧
      ClosedDrawing (Table L (Flag.point (Q:=KernelEdges J) (e:=e) (f:=f)))) ∧
    (∀ j, Generator F (east p) j ↔ SupportedOne F (east p) (north p) j) ∧
    (∀ j, Generator F (east p) j → OneReport F (east p) (north p) j) := by
  intro J F k p cov s
  have r := one_datum.mpr (self_consistent.mp (k.under k.both.1))
  obtain ⟨L,b,c,_⟩ := r.prior.prior.partner
  obtain ⟨j,l,g,_⟩ := (closure_iff.mp c).solution cov s
  exact ⟨r,(one_decoder h.2 v).mp (supplied_missing (direct_dual.mp k).1 v),k.measure_arithmetic v,j,⟨_,b,l⟩,
    fun i => (g i).trans (supported_polarTransport.symm.trans supported_one),
    fun i t => one_report (supported_polarTransport.mpr ((g i).mp t))⟩

theorem one_closed (h : ClosedDrawing K) :
    ∃ e f o b, let Q := TableEdges K
      Normalized Q e f o ∧ AreaReplay Q e b K ∧
      (∃ J L, (Agree J K ∨ Agree L K) ∧ Polar.Closure J L e f o ∧
        OneState J e f o ∧ LocalCharts J e f o) ∧
      (∃ j l, Opposite Q e f j l ∧ j≠l ∧ ∀ x, SupportedOne Q e f x ↔ x=j ∨ x=l) ∧
      (∀ j, Generator Q e j ↔ SupportedOne Q e f j) ∧
      (∀ j, Generator Q e j → OneReport Q e f j) := by
  obtain ⟨e,f,o,b,n,a,⟨J,L,r,c,_⟩,⟨j,l,v,d,t⟩,g,_⟩ := Reproduction.closed_solution h
  have m := fixed_datum.mpr (closure_iff.mp c).1
  have u := fixed_datum.mp m
  refine ⟨e,f,o,b,n,a,⟨J,L,r,c,one_datum.mpr u,
      local_charts.mpr (chart_datum.mpr u)⟩,
    ⟨j,l,v,d,fun x => supported_one.symm.trans (supported_tableResponse.trans (t x))⟩,
    fun x => (g x).trans (supported_tableResponse.symm.trans supported_one),
    fun i h => one_report (supported_tableResponse.mpr ((g i).mp h))⟩

#print axioms one_table
#print axioms AdmitsLift.one_solution
#print axioms one_closed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
