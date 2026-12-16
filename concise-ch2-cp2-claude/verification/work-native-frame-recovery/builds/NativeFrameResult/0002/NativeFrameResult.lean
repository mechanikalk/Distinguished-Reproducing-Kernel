import NativeFrameMetric
import NativeFrameRing
import NativeFrameAnti

/-! One labelled point for the incidence construction. None for the
table construction. The proof of joint geometry remains visible. -/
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

variable {K : X → X → X → Prop} {M : X → X → X → X → Prop}

namespace Projective

structure Foundations (Q : X → X → Prop) (e : X) : Prop where
  numbers : Arithmetic Q e
  readings : Measurements Q e
  full : CompleteReadings Q e ↔ ∀ x, ¬ Q x x
  return_iff : (∀ x y, Q x y ↔ MeasuredEdges (metric Q e true) x y) ↔ CompleteReadings Q e
  return_kernel : ∀ x y, Q x y ↔ KernelEdges (kernel Q e true) x y
  constants : ∀ x y, ConstantRow (kernel Q e true) x y ↔ Origin Q x ∧ y=e
  pairing_action : ∀ S, (∀ x, ∃ y, S x y) → (∀ y, ∃ x, S x y) →
    (KeepsLabels (kernel Q e true) S ↔ KeepsLabels (pairing Q e) S)

theorem foundations (h : Three Q e f i) : Foundations Q e := by
  have k := kernel_returns h
  refine ⟨arithmetic h,measurements h,complete_iff h,returns h,k.read.incidence,k.constant,?_⟩
  intro S total onto
  apply (k.symmetry total onto).trans
  exact ⟨fun d {_ _ _ _} sx sy z => (projective_pairing h _ _ z).trans
    ((d sx sy z).trans (projective_pairing h _ _ z).symm),
    fun d {_ _ _ _} sx sy z => (projective_pairing h _ _ z).symm.trans
      ((d sx sy z).trans (projective_pairing h _ _ z))⟩

def FromTable (K : X → X → X → Prop) (T : X → Prop) :=
  ∃ o e, ConstantRow K o e ∧ T e

theorem from_table (h : RealizesKernel Q e f i K) (T : X → Prop) :
    FromTable K T ↔ T e := by
  obtain ⟨o,ho⟩ := h.1.ground.2.reflection.origin
  exact ⟨fun ⟨_,_,c,t⟩ => ((h.constant _ _).mp c).2 ▸ t,
    fun t => ⟨o,e,(h.constant _ _).mpr ⟨ho,rfl⟩,t⟩⟩

/-- Only the input table occurs in this statement. -/
def Rebuilt (K : X → X → X → Prop) :=
  let Q := KernelEdges K
  FromTable K (Foundations Q) ∧
  (∀ x y z, K x y z ↔ FromTable K (fun e => kernel Q e true x y z)) ∧
  (∀ x y t, Observation.interpolated K x y t ↔ FromTable K (fun e => pairing Q e x y t)) ∧
  (∀ s x y q t, (Observation.cubic K).metric s x y q t ↔
    FromTable K (fun e => metric Q e s x y q t)) ∧
  (∀ S, TableSelected K S ↔ (Observation.cubic K).Oriented S)

theorem rebuild (c : Observation.ReproducesKernel K) : Rebuilt K := by
  obtain ⟨e,f,i,b⟩ := Observation.certified_iff.mp c.1
  have d := Observation.decoded_self b
  have h : RealizesKernel (KernelEdges K) e f i K :=
    ⟨b.joint,fun x y z => (c.2 _ _ _).trans (d.kernel _ x y z)⟩
  exact ⟨(from_table h _).mpr (foundations h.1),
    fun x y z => (h.2 _ _ _).trans ((kernel_iff h.1 true x y z).symm.trans
      (from_table h (fun e => kernel (KernelEdges K) e true x y z)).symm),
    fun x y t => (Observation.interpolate c x y t).trans ((d.pairing x y t).trans
      ((projective_pairing h.1 x y t).symm.trans
        (from_table h (fun e => pairing (KernelEdges K) e x y t)).symm)),
    fun s x y q t => (d.metric s x y q t).trans ((metric_iff h.1 s x y q t).symm.trans
      (from_table h (fun e => metric (KernelEdges K) e s x y q t)).symm),
    Observation.table_recovery c⟩

theorem recognize :
    Observation.ReproducesKernel K ↔ (Observation.cubic K).Certified ∧ Rebuilt K := by
  refine ⟨fun c => ⟨c.1,rebuild c⟩,?_⟩
  rintro ⟨c,r⟩
  obtain ⟨e,f,i,b⟩ := Observation.certified_iff.mp c
  refine ⟨c,fun x y z => (r.2.1 x y z).trans ?_⟩
  have d := Observation.decoded_self b
  apply Iff.trans _ (d.kernel true x y z).symm
  apply Iff.trans _ (kernel_iff b.joint true x y z)
  constructor
  · rintro ⟨o,a,co,t⟩
    exact ((b.labels o a).mp co).2 ▸ t
  · intro t
    obtain ⟨o,ho⟩ := b.joint.ground.2.reflection.origin
    exact ⟨o,e,(b.labels o e).mpr ⟨ho,rfl⟩,t⟩

#print axioms foundations
#print axioms rebuild
#print axioms recognize
end Projective

structure FrameReport (Q : X → X → Prop) (e f i : X) : Prop where
  prior : Report Q e f i
  point_sum : ∀ x y z, AddPoint Q e f x y z ↔ IntrinsicSum Q x y z
  frame : ∀ o, Origin Q o → ∀ g, Three Q e g i ↔
    Plus Q e g o e e ∧ Plus Q e g e o e ∧ Reverser Q e g i
  pointed : Projective.Foundations Q e
  projective : Observation.Decoded (Observation.projective Q e) Q e f
  cubic : ∀ K, RealizesKernel Q e f i K →
    Observation.Decoded (Observation.cubic K) Q e f ∧ Projective.Rebuilt K ∧
    (∀ S, TableAction K S ↔ PairAction Q e f S) ∧
    (∀ S, TableSelected K S ↔ SelectedMotion Q e f S) ∧
    ∃ j, Opposite Q e f i j ∧ i≠j ∧
      TableSelected K (PhaseTurn Q e f i) ∧ TableSelected K (PhaseTurn Q e f j) ∧
      (¬ PhaseTurn Q e f j e i) ∧
      (∀ x y, PhaseTurn Q e f j x y ↔ PhaseTurn Q e f i y x) ∧
      ∀ S, TableSelected K S ↔ PresentsPhase Q e f i S ∨ PresentsPhase Q e f j S
  measured : ∀ M, RealizesMeasures Q e f i M → AllDiagonals M →
    Observation.Decoded (Observation.measured M) Q e f ∧
    Projective.CompleteReadings (MeasuredEdges M) e
  symmetry : ∀ p : Relabel Q Q, p.send e=e → ∀ s,
    MeasuresFixed (Metric Q e f s) p.send ∧
    (KernelFixed (KernelGraph Q e f s) p.send ↔ p.send i=i)
  separation : ∃ p : Relabel Q Q, p.send e=e ∧ p.send f=f ∧
    (∀ s, MeasuresFixed (Metric Q e f s) p.send) ∧
    ∀ s, ¬ KernelFixed (KernelGraph Q e f s) p.send

theorem frame_report (h : Three Q e f i) : FrameReport Q e f i := by
  refine ⟨report h,intrinsic_sum h,fun _ ho _ => calibrated_frame h ho,
    Projective.foundations h,Observation.projective_decoded h,?_,?_,
    fun _ pe s => ⟨measures_fixed h pe s,signed_stabilizer h pe s⟩,?_⟩
  · intro K k
    exact ⟨Observation.cubic_decoded k,Projective.rebuild
      (Observation.recognize_kernel.mpr ⟨_,_,_,_,k⟩),k.actions,k.selected,k.phases⟩
  · intro M m all
    obtain ⟨a,c,_,full,_⟩ := Projective.exact_measures
      (Observation.recognize_measures.mpr ⟨all,_,_,_,_,m⟩)
    have b := Observation.measured_based m all
    obtain ⟨o,ho⟩ := b.joint.ground.2.reflection.origin
    exact ⟨Observation.measured_decoded m all,((b.labels o a).mp ((c o a).mpr ⟨ho,rfl⟩)).2 ▸ full⟩
  · obtain ⟨p,a,b,_,_,d,g⟩ := strict_separation h
    exact ⟨p,a,b,d,g⟩

#print axioms frame_report
end Concise.NativeIncidenceDiagram.LocalBook.Profile
