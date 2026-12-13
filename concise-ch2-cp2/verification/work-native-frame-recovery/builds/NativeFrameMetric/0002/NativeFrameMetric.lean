import NativeFrameCalculus
import NativeFrameRecognition

/-! On the natural domain the direct construction has unique normalized
readings. Exact return of the measured incidence forces definiteness
and total compact readings. Equality is tested on incidence rows. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}


namespace Projective

structure Measurements (Q : X → X → Prop) (e : X) : Prop where
  value : ∀ x y, ∃ z, pairing Q e x y z ∧ ∀ w, pairing Q e x y w → w=z
  boundary : ∀ y, ¬ domain Q e false e y
  exists_iff : ∀ s x y, domain Q e s x y ↔ ∃ q t, metric Q e s x y q t
  unique : ∀ s x y q t, metric Q e s x y q t →
    (∀ z, quadrance Q e s x y z ↔ z=q) ∧ (∀ z, spread Q e s x y z ↔ z=t)
  normalized : ∀ s x y q t, metric Q e s x y q t →
    star Q e q q ∧ star Q e t t ∧ plus Q e q t e
  symmetric : ∀ s x y q t, metric Q e s x y q t ↔ metric Q e s y x q t
  incident : ∀ x y t, spread Q e true x y t → (Origin Q t ↔ Q x y)
  pole : ∀ x y t, spread Q e false x y t → (Origin Q t ↔ pairing Q e x y e)

def CompleteReadings (Q : X → X → Prop) (e : X) :=
  (∀ x z, pairing Q e x x z → (Origin Q z ↔ Origin Q x)) ∧
  (∀ x y, domain Q e true x y) ∧
  (∀ x y q, quadrance Q e true x y q → (Origin Q q ↔ SameRow Q x y))

variable (h : Three Q e f i)
include h

theorem measurements : Measurements Q e := by
  have m := h.mixed_metric
  constructor
  · intro x y
    obtain ⟨z,p,one⟩ := m.pairing x y
    exact ⟨z,(projective_pairing h _ _ _).mpr p,
      fun _ g => one _ ((projective_pairing h _ _ _).mp g)⟩
  · exact fun y d => m.boundary y ((domain_iff h _ _ _).mp d)
  · exact fun s x y => (domain_iff h _ _ _).trans ((m.domain s x y).trans
      (exists_congr fun q => exists_congr fun t => (metric_iff h s x y q t).symm))
  · intro s x y q t g
    obtain ⟨a,b⟩ := m.unique s x y q t ((metric_iff h _ _ _ _ _).mp g)
    exact ⟨fun z => (quadrance_iff h _ _ _ _).trans (a z),
      fun z => (spread_iff h _ _ _ _).trans (b z)⟩
  · intro s x y q t g
    obtain ⟨a,b,c⟩ := m.normalized s x y q t ((metric_iff h _ _ _ _ _).mp g)
    exact ⟨(star_iff h _ _).mpr a,(star_iff h _ _).mpr b,(projective_plus h _ _ _).mpr c⟩
  · exact fun s x y q t => (metric_iff h _ _ _ _ _).trans
      ((m.metric_symm s x y q t).trans (metric_iff h _ _ _ _ _).symm)
  · exact fun x y t g => m.incident x y t ((spread_iff h _ _ _ _).mp g)
  · exact fun x y t g => (m.pole x y t ((spread_iff h _ _ _ _).mp g)).trans
      (projective_pairing h _ _ _).symm

theorem complete_iff : CompleteReadings Q e ↔ ∀ x, ¬ Q x x := by
  constructor
  · exact fun c x => ((h.compact_domain _ _).mp ((domain_iff h _ _ _).mp (c.2.1 x x))).1
  · intro clean
    exact ⟨fun _ _ g => h.definite_of_no_loop clean ((projective_pairing h _ _ _).mp g),
      fun x y => (domain_iff h _ _ _).mpr (h.compact_of_no_loop clean x y),
      fun _ _ _ g => h.quadrance_row clean ((quadrance_iff h _ _ _ _).mp g)⟩

theorem returns : (∀ x y, Q x y ↔ MeasuredEdges (metric Q e true) x y) ↔
    CompleteReadings Q e := by
  refine Iff.trans ?_ (((measurement_return h).trans (diagonal_iff h)).trans (complete_iff h).symm)
  have compare (x y : X) : MeasuredEdges (metric Q e true) x y ↔
      MeasuredEdges (Readings Q e f) x y :=
    exists_congr fun q => exists_congr fun t => exists_congr fun a =>
      and_congr (metric_iff h true x y q t) (metric_iff h true x x t a)
  exact ⟨fun d x y => (d x y).trans (compare _ _),fun d x y => (d x y).trans (compare _ _).symm⟩

theorem kernel_returns :
    RealizesKernel Q e f i (kernel Q e true) := ⟨h,kernel_iff h true⟩

theorem measures_return :
    RealizesMeasures Q e f i (metric Q e true) := ⟨h,metric_iff h true⟩

omit h in
theorem exact_measures {M : X → X → X → X → Prop} (c : Observation.ReproducesMeasures M) :
    ∃ e, (∀ x y, (∃ a, M a a x y) ↔ Origin (MeasuredEdges M) x ∧ y=e) ∧
      Measurements (MeasuredEdges M) e ∧ CompleteReadings (MeasuredEdges M) e ∧
      ∀ x y q t, M x y q t ↔ metric (MeasuredEdges M) e true x y q t := by
  obtain ⟨e,f,i,b⟩ := Observation.certified_iff.mp c.1
  have out (x y q t : X) : M x y q t ↔ metric (MeasuredEdges M) e true x y q t :=
    (c.2 x y q t).trans (((Observation.decoded_self b).metric true x y q t).trans
      (metric_iff b.joint true x y q t).symm)
  refine ⟨e,b.labels,measurements b.joint,(returns b.joint).mp ?_,out⟩
  exact fun x y => exists_congr fun q => exists_congr fun t => exists_congr fun a =>
    and_congr (out x y q t) (out x x t a)

#print axioms measurements
#print axioms complete_iff
#print axioms returns
#print axioms kernel_returns
#print axioms exact_measures
end Projective
end Concise.NativeIncidenceDiagram.LocalBook.Profile
