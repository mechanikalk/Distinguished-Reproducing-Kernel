import NativeDirectionAlign
import NativeDirectionRangeRow

/-! Every nonzero spread attained by a compact measurement occurs
in each row, with the same quadrance. The row at the origin detects
exactly these pairs. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
open Seed
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop} {e f i x y q t o : X}
variable (p : ReciprocalPanel Q e f i) (c : Basis.Centered Q e)
include p c

theorem factor_reading (m : Metric Q e f true x y q t) (nt : ¬ Origin Q t) :
    Flow.Ratio Q e f q t := by
  obtain ⟨a,S,ra,act,xa⟩ := row_to_axis p c x
  obtain ⟨_,yb⟩ := act.total y
  have ab := (Flow.move_metric act xa yb).mp m
  have qt := (p.normalized ab).2.2
  obtain ⟨_,d,_,inv,u,form,v,star,_,prod,div,_⟩ := ab
  have nu : NormGraph Q e f u _ := ⟨v,star,p.drawing_comm prod⟩
  obtain ⟨_,nz,sum⟩ := axis_gap p ((Basis.centered_iff p).mp c).2 ra d form nu
  exact gap_ratio p nu nz sum inv div qt nt

theorem ratio_row (g : Flow.Ratio Q e f q t) (x : X) : ∃ y, Metric Q e f true x y q t := by
  obtain ⟨u,S,ru,act,xu⟩ := row_to_axis p c x
  obtain ⟨_,_,nw,inc,inv,qt⟩ := g
  obtain ⟨d,sums⟩ := (Basis.centered_iff p).mp c
  obtain ⟨v,m⟩ := axis_row p (Basis.no_loops p d) sums ru nw inc inv qt
  obtain ⟨y,yv⟩ := act.onto v
  exact ⟨y,(Flow.move_metric act xu yv).mpr m⟩

theorem repeatable : Flow.Repeatable Q e := by
  intro x y q t m ne r
  have nz : ¬ Origin Q t := fun zero => ne ((p.measurements.incident _ _ t ⟨q,m⟩).mp zero)
  obtain ⟨s,g⟩ := ratio_row p c (factor_reading p c ((p.metric_iff _ _ _ _ _).mp m) nz) r
  exact ⟨s,(p.metric_iff _ _ _ _ _).mpr g⟩

theorem origin_range (ho : Origin Q o) (q t : X) :
    (∃ y, Projective.metric Q e true o y q t) ↔
    (∀ x, ∃ y, Projective.metric Q e true x y q t) :=
  ⟨fun ⟨y,m⟩ => repeatable p c m (ho y),fun all => all o⟩

theorem ratio_iff (q t : X) :
    Flow.Ratio Q e f q t ↔ ∀ x, ∃ y, Projective.metric Q e true x y q t := by
  constructor
  · intro g x
    obtain ⟨y,m⟩ := ratio_row p c g x
    exact ⟨y,(p.metric_iff _ _ _ _ _).mpr m⟩
  · intro all
    obtain ⟨o,ho⟩ := p.reflection.origin
    obtain ⟨y,m⟩ := all o
    exact factor_reading p c ((p.metric_iff _ _ _ _ _).mp m)
      (fun zero => ho y ((p.measurements.incident _ _ t ⟨q,m⟩).mp zero))

#print axioms factor_reading
#print axioms ratio_row
#print axioms repeatable
#print axioms origin_range
#print axioms ratio_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
