import NativeReplaySpan
import NativeReplayFiniteRecovery
import NativeReplayPencilRecovery

/-! Simultaneous conditions on a single incidence structure.
There is no fixed Boolean table, chart, pairing or limit selector in
the input. The three drawing tests all use the same imaginary mark. -/
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (ChartMap)
open NativeCauchyScalars (imag)
open NativeRelationSelection (orthogonal)
variable {X : Type} {Q : X → X → Prop} {e f i : X}

structure Ground (Q : X → X → Prop) (e f i : X) : Prop where
  noBox : ¬ Box Q
  grid : LeanPencils Q e f
  finite : LeanDrawings Q e f i
  rapid : RapidTests Q e f i
  hits : MeetsEdges Q e f i

def MarkedChart (Q : X → X → Prop) (e f i : X) :=
  ∃ C : ChartMap Q, C.E=e ∧ C.F=f ∧ C.axisPoint imag=i

theorem chart_ground (C : ChartMap Q) : Ground Q C.E C.F (C.axisPoint imag) := by
  have d := limits_iff.mpr (chart_limits C)
  exact ⟨((asRelabel C).plane.mp ((plane_iff _).mpr rfl)).2,chart_leanPencils C,
    chart_leanDrawings C,d.rapid,d.meets⟩

theorem RapidTests.full_limits (r : RapidTests Q e f i) (s : Separates Q e f i)
    (h : Finishes Q e f i) (a : DenseAxis Q e f i) : DrawingLimits Q e f i :=
  ⟨h,s,a,RapidGraph.preserved r.plus,RapidGraph.preserved r.times,fun x y => r.star x y⟩

theorem HasPartialAxis.full_axis (h : HasPartialAxis Q e f i) (a : DenseAxis Q e f i) :
    ∃ s, AxisData Q e f s ∧ s imag=i := by
  obtain ⟨s,t,hs⟩ := h
  refine ⟨s,⟨t.zero,t.one,?_,t.add,t.mul,t.conjugate⟩,((hs _ _).mp Written.imag.named).symm⟩
  intro x hx
  obtain ⟨b,hb⟩ := reached_iff.mp (a x hx)
  exact ⟨b,((hs b x).mp hb).symm⟩

theorem LeanPencils.marked (p : LeanPencils Q e f) (hb : ¬ Box Q)
    (a : ∃ s, AxisData Q e f s ∧ s imag=i) : MarkedChart Q e f i := by
  obtain ⟨s,h,hi⟩ := a
  obtain ⟨C,he,hf,hs⟩ := p.chart h hb
  exact ⟨C,he,hf,(hs _).trans hi⟩

theorem Ground.chart (g : Ground Q e f i) : MarkedChart Q e f i := by
  have sep : Separates Q e f i := g.rapid.separates g.finite g.grid
  have lim : Finishes Q e f i := g.rapid.finishes sep
  have coh : Coherent Q e f i := Finishes.coherent lim sep
  have fin := g.finite.finite coh
  have a : HasPartialAxis Q e f i := Finishes.partial_axis lim fin g.rapid coh
  have dense := a.dense g.grid g.noBox g.hits
  exact g.grid.marked g.noBox (a.full_axis dense)

theorem ground_iff (Q : X → X → Prop) (e f i : X) :
    Ground Q e f i ↔ MarkedChart Q e f i := by
  refine ⟨Ground.chart,?_⟩
  rintro ⟨C,rfl,rfl,rfl⟩
  exact chart_ground C

theorem ground_calibrates : Ground Q e f i ↔ ¬ Box Q ∧ Calibrates Q e f i := by
  constructor
  · intro g
    obtain ⟨C,rfl,rfl,rfl⟩ := g.chart
    exact ⟨g.noBox,chart_calibrates C⟩
  · rintro ⟨hb,hd⟩
    obtain ⟨C,rfl,rfl,rfl,_⟩ := hd.chart hb
    exact chart_ground C

def AdmitsGround (Q : X → X → Prop) := ∃ e f i, Ground Q e f i

theorem admits_ground_iff (Q : X → X → Prop) : AdmitsGround Q ↔ Compatible Q := by
  constructor
  · rintro ⟨e,f,i,h⟩
    obtain ⟨C,_⟩ := h.chart
    exact (compatible_iff _).mpr ⟨asRelabel C⟩
  · rintro ⟨ha,e,f,i,h⟩
    exact ⟨e,f,i,ground_calibrates.mpr ⟨((unmarked _).mp ha).2,h⟩⟩

theorem Ground.laws (g : Ground Q e f i) : Foundations Q e f := by
  obtain ⟨C,rfl,rfl,_⟩ := g.chart
  exact foundations (asRelabel C) (chart_frame C)

#print axioms Ground
#print axioms Ground.chart
#print axioms ground_iff
#print axioms admits_ground_iff
#print axioms Ground.laws
end Concise.NativeIncidenceDiagram
