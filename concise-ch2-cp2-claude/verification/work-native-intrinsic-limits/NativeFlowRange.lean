import NativeFlowOrbit
import NativeFlowChannel
import NativeFlowGap
import NativeFlowRow

/-! For nonzero spread, every attained pair of labels occurs in every
row. First reduce the source to the axis, then move the construction
at an axial target back to the requested row. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
open Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

variable {q : X} (h : Three Q e f i) (reach : ReachedStep Q e f i)
include h reach

theorem factor_reading (m : Metric Q e f true x y q t) (nt : ¬ Origin Q t) :
    Ratio Q e f q t := by
  obtain ⟨a,S,ra,act,xa⟩ := row_to_axis h reach x
  obtain ⟨b,yb⟩ := act.total y
  have ab := (move_metric act xa yb).mp m
  have qt := ((panel_of_three h).normalized ab).2.2
  obtain ⟨_,d,_,inv,u,form,v,c,_,prod,div,_⟩ := ab
  have nu : NormGraph Q e f u _ := ⟨v,c,h.drawing_comm prod⟩
  obtain ⟨_,nz,sum⟩ := axis_gap h reach ra d form nu
  exact gap_ratio h nu nz sum inv div qt nt

theorem ratio_row (g : Ratio Q e f q t) (x : X) : ∃ y, Metric Q e f true x y q t := by
  obtain ⟨u,S,ru,act,xu⟩ := row_to_axis h reach x
  obtain ⟨_,_,nw,inc,inv,qt⟩ := g
  obtain ⟨v,m⟩ := axis_row h reach ru nw inc inv qt
  obtain ⟨y,yv⟩ := act.onto v
  exact ⟨y,(move_metric act xu yv).mpr m⟩

theorem repeatable : Repeatable Q e := by
  intro x y q t m ne r
  have p := panel_of_three h
  have nz : ¬ Origin Q t := fun zero => ne ((p.measurements.incident _ _ t ⟨q,m⟩).mp zero)
  obtain ⟨s,g⟩ := ratio_row h reach (factor_reading h reach ((p.metric_iff _ _ _ _ _).mp m) nz) r
  exact ⟨s,(p.metric_iff _ _ _ _ _).mpr g⟩

#print axioms factor_reading
#print axioms ratio_row
#print axioms repeatable
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
