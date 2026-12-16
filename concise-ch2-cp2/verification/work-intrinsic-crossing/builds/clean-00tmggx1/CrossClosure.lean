import CrossDual
import CrossTrace

/-! Use the same graph for construction and recognition. A global crossing
chooses concrete points. It has no limit, arithmetic or sign clauses. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {d g k s : X}

theorem cross_signed (a : Basis.Full Q e f i) (sign : Bool) :
    let K := CrossDual Q e f sign
    Flow.ClosedTable K ∧ Equivalent Q (TableEdges K) ∧
      (Pole K ↔ sign=false) ∧ (WholeComparison K ↔ sign=true) := by
  intro K
  have h := a.intrinsic.inputs
  have g : Agree K (Dual Q e sign) := fun _ _ _ => cross_dual_iff h (full_sweep a)
  have closed := Flow.close_of_dual (Basis.full_iff.mp a) sign g
  have pole := (complete_of_dual h sign g).2
  refine ⟨closed,fun x y => ((panel_of_three h).table_edges sign x y).trans (g.table x y).symm,
    pole,(closed_whole_iff closed).trans ?_⟩
  cases sign
  · exact ⟨fun clear => (clear (pole.mpr rfl)).elim, fun eq => Bool.noConfusion eq⟩
  exact ⟨fun _ => rfl, fun _ p => Bool.noConfusion (pole.mp p)⟩

theorem crossing_pair (h : Three Q e f i) (op : Crossing Q B) :
    Basis.Full Q e f i ∧
    (∀ sign, let K := CrossDual Q e f sign
      Flow.ClosedTable K ∧ Equivalent Q (TableEdges K) ∧
      (Pole K ↔ sign=false) ∧ (WholeComparison K ↔ sign=true)) ∧
    ∀ x y z, let K := CrossDual Q e f true
      K x y z ↔ CrossDual (Links K) e f true x y z := by
  have a := crossing_full h op
  have real : RealizesKernel Q e f i (CrossDual Q e f true) :=
    ⟨h,fun _ _ _ => (cross_dual_iff h (full_sweep a)).trans
      ((panel_of_three h).dual_iff true _ _ _)⟩
  exact ⟨a,cross_signed a,cross_reproduction (whole_of_full a real) real⟩

theorem crossing_completion (t : InitialTable K) (op : Crossing (TableEdges K) B) :
    Flow.ClosedTable K ∧ (WholeComparison K ↔ ¬ Pole K) := by
  obtain ⟨_,_,_,sign,r,_,_,graph,_⟩ := t.solution
  have c := Flow.close_of_dual (Basis.full_iff.mp (crossing_full r.inputs op)) sign graph
  exact ⟨c,closed_whole_iff c⟩

theorem cross_classification :
    Flow.ClosedTable K ↔ ∃ e f i sign, let Q := TableEdges K
      Basis.Full Q e f i ∧ Agree K (CrossDual Q e f sign) := by
  constructor
  · intro d
    obtain ⟨e,f,i,b,r,_,g⟩ := d.output
    have a := Basis.full_iff.mpr r
    exact ⟨e,f,i,b,a,fun _ _ _ => (g _ _ _).trans
      (cross_dual_iff r.1.inputs (full_sweep a)).symm⟩
  rintro ⟨_,_,_,b,a,g⟩
  exact Flow.close_of_dual (Basis.full_iff.mp a) b (fun _ _ _ =>
    (g _ _ _).trans (cross_dual_iff a.intrinsic.inputs (full_sweep a)))

theorem crossing_wlpo (h : Three Q e f i) (op : Crossing Q B) (bits : Nat → Bool) :
    (∀ n, bits n = false) ∨ ¬ (∀ n, bits n = false) :=
  sweep_wlpo h (full_sweep (crossing_full h op)) bits

#print axioms cross_signed
#print axioms crossing_pair
#print axioms crossing_completion
#print axioms cross_classification
#print axioms crossing_wlpo
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
