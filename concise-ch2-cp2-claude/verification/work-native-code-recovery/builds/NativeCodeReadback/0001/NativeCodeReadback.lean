import NativeCodeLabels

/-! Interpret the operations again using only the decoded incidence,
and compare every output with the original. Only pointwise logical
equivalence is used, including for the second application of the metric. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop}
variable {e f i x y z w o u v : X} {a b c p q l : Y}

open NativeIncidencePlane (Power KernelGraph Bit Both EitherBit)
variable {P : X → X → Prop}

structure Readback (Q P : X → X → Prop) (e f : X) : Prop where
  incidence : ∀ x y, Q x y ↔ P x y
  zero : ∀ x, Origin Q x ↔ Origin P x
  line : ∀ x, Radial Q e x ↔ Radial P e x
  grid : ∀ x y z, Grid Q e f x y z ↔ Grid P e f x y z
  plus : ∀ x y z, Plus Q e f x y z ↔ Plus P e f x y z
  minus : ∀ x y z, Difference Q e f x y z ↔ Difference P e f x y z
  times : ∀ x y z, Times Q e f x y z ↔ Times P e f x y z
  inverse : ∀ x y, Inverse Q e f x y ↔ Inverse P e f x y
  power : ∀ x n z, Power Q e f x n z ↔ Power P e f x n z
  star : ∀ x y, Conjugate Q e f x y ↔ Conjugate P e f x y
  signals : ∀ x, Idempotent Q e f x ↔ Idempotent P e f x
  both : ∀ x y z, Both Q e f x y z ↔ Both P e f x y z
  either : ∀ x y z, EitherBit Q e f x y z ↔ EitherBit P e f x y z
  pairing : ∀ x y z, Pairing Q e f x y z ↔ Pairing P e f x y z
  kernel : ∀ s x y z, KernelGraph Q e f s x y z ↔ KernelGraph P e f s x y z
  domain : ∀ s x y, MetricDomain Q e f s x y ↔ MetricDomain P e f s x y
  metric : ∀ s x y q t, Metric Q e f s x y q t ↔ Metric P e f s x y q t
  quadrance : ∀ s x y z, Quadrance Q e f s x y z ↔ Quadrance P e f s x y z
  spread : ∀ s x y z, Spread Q e f s x y z ↔ Spread P e f s x y z

theorem readback (e f : X) (same : ∀ x y, Q x y ↔ P x y) : Readback Q P e f := by
  let g : Relabel Q P := ⟨fun x => x,fun eq => eq,fun x => ⟨x,rfl⟩,same⟩
  have bits (x : X) : Bit Q e x ↔ Bit P e x := or_congr (g.origin x) Iff.rfl
  refine ⟨same,g.origin,g.radial e,g.grid e f,g.plus e f,g.difference e f,g.times e f,
    g.inverse e f,g.power e f,g.conjugate e f,fun x => g.times e f x x x,
    fun x y z => and_congr (bits x) (and_congr (bits y) (g.times e f x y z)),?_,
    g.pairing e f,g.kernel e f,g.metricDomain e f,g.metric e f,g.quadrance e f,g.spread e f⟩
  intro x y z
  refine and_congr (bits x) (and_congr (bits y) ?_)
  exact ⟨fun ⟨s,p,a,b,c⟩ => ⟨s,p,(g.plus e f x y s).mp a,(g.times e f x y p).mp b,
      (g.difference e f s p z).mp c⟩,
    fun ⟨s,p,a,b,c⟩ => ⟨s,p,(g.plus e f x y s).mpr a,(g.times e f x y p).mpr b,
      (g.difference e f s p z).mpr c⟩⟩

theorem kernel_readback (h : Three Q e f i) : Readback Q (KernelEdges (Compact Q e f)) e f :=
  readback e f (kernel_edges h)

theorem measure_readback (h : Three Q e f i) :
    Readback Q (MeasuredEdges (Readings Q e f)) e f ↔ AllDiagonals (Readings Q e f) :=
  ⟨fun g => (measurement_return h).mp g.incidence,
   fun d => readback e f ((measurement_return h).mpr d)⟩

theorem opaque_readback {V : Type} (h : Three Q e f i) (name : X → V)
    (inj : ∀ u v, name u=name v → u=v)
    (d : AllDiagonals (Labelled (Readings Q e f) name)) :
    let M := Labelled (Readings Q e f) name
    Readback Q (MeasuredEdges M) e f ∧ Readback Q (ByQuadrance M) e f :=
  ⟨readback e f (fun x y => (label_tests name inj h d x y).1),
    readback e f (fun x y => (label_tests name inj h d x y).2.1)⟩

theorem drawn_return (h : Three Q e f i)
    (dx : DrawnPoint Q e f i x) (dy : DrawnPoint Q e f i y) :
    ∃ q t d a, Readings Q e f x y q t ∧ Readings Q e f x x d a ∧
      (Q x y ↔ t=d) ∧ (Q x y ↔ q=a) := by
  obtain ⟨q,t,g⟩ := (h.mixed_metric.domain true x y).mp (h.drawn_compact dx dy)
  obtain ⟨d,a,r⟩ := (h.mixed_metric.domain true x x).mp (h.drawn_compact dx dx)
  exact ⟨_,_,_,_,g,r,measured_pair h g r⟩

#print axioms kernel_readback
#print axioms measure_readback
#print axioms opaque_readback
#print axioms drawn_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile
