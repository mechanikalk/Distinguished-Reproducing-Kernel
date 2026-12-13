import NativeSeedMeasured
import NativeSeedInitial

/-! Two directions of recovery. A consistent partial table supplies
both signed kernels, and full compact readings return the incidence
that generated them. No supplied numerical labels are needed. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

open Projective (Mark exponent metric)
variable {K : X → X → X → Prop} {M : X → X → X → X → Prop}

def Measures (M : X → X → X → X → Prop) := ∃ e f i, PartialReadings M e f i

theorem from_measures (h : Measures M) :
    ∃ e f, (∀ w, ReadingUnit M w ↔ w=e) ∧
      Equivalent (MeasuredEdges M) (ByQuadrance M) ∧ Recovery (MeasuredEdges M) e f ∧
      (∀ a x, Radial (MeasuredEdges M) e a → Mark (MeasuredEdges M) e x →
        AxisValue (MeasuredEdges M) e (exponent (MeasuredEdges M) e a x)) ∧
      (∀ b, Generated (Dual (MeasuredEdges M) e b)) ∧
      Filled (Fill M) ∧ Covers M (Fill M) ∧ Measures (Fill M) ∧
      (∀ x y q t, Fill (Fill M) x y q t ↔ Fill M x y q t) ∧
      ∀ N, Measures N → Covers M N → Equivalent (MeasuredEdges M) (MeasuredEdges N) →
        Filled N → ∀ x y q t, N x y q t ↔ Fill M x y q t := by
  obtain ⟨e,f,i,p⟩ := h
  refine ⟨e,f,p.label,p.both_tests,p.panel.recover,p.powers,
    fun b => ⟨_,_,_,_,b,p.geometry,fun _ _ _ => Iff.rfl⟩,
    p.total,p.covers,⟨_,_,_,p.complete⟩,p.unchanged,?_⟩
  rintro N ⟨_,_,_,n⟩
  exact p.unique n

namespace ReciprocalPanel
variable (h : ReciprocalPanel Q e f i)
include h

theorem metric_edges (x y : X) :
    MeasuredEdges (metric Q e true) x y ↔ Q x y ∧ ¬ Q x x ∧ ¬ Q y y := by
  constructor
  · rintro ⟨q,t,a,g,d⟩
    exact ⟨(h.measured_incidence g d).1.mpr rfl,(h.defined _ _).mp ⟨q,t,g⟩⟩
  · rintro ⟨hit,l,r⟩
    obtain ⟨q,t,g⟩ := (h.defined x y).mpr ⟨l,r⟩
    obtain ⟨a,b,d⟩ := (h.defined x x).mpr ⟨l,l⟩
    obtain rfl := (h.measured_incidence g d).1.mp hit
    exact ⟨_,_,_,g,d⟩

theorem returns (clean : ∀ x, ¬ Q x x) : Equivalent Q (MeasuredEdges (metric Q e true)) :=
  fun x y => ⟨fun g => (h.metric_edges x y).mpr ⟨g,clean x,clean y⟩,
    fun j => ((h.metric_edges x y).mp j).1⟩

theorem measure_iff : Measures (metric Q e true) ↔ ∀ x, ¬ Q x x := by
  constructor
  · rintro ⟨_,_,_,n⟩ x loop
    obtain ⟨o,ho⟩ := h.reflection.origin
    have xo : Origin (MeasuredEdges (metric Q e true)) x :=
      fun y a => ((h.metric_edges x y).mp a).2.1 loop
    have oo : Origin (MeasuredEdges (metric Q e true)) o :=
      fun y a => ho y ((h.metric_edges o y).mp a).1
    exact (n.panel.moves.zero_unique xo oo ▸ ho : Origin Q x) x loop
  · intro clean
    have d := h.returns clean
    exact ⟨e,f,i,d.geometric (geometric_iff.mpr h),fun a => (d.metric _ _ _ _ _ _).mp a⟩

theorem recover_metric (clean : ∀ x, ¬ Q x x) :
    let M := metric Q e true
    Measures M ∧ (∀ x y q t, Fill M x y q t ↔ M x y q t) ∧
    Recovery (MeasuredEdges M) e f ∧
    ∀ b, Agree (Dual Q e b) (Dual (MeasuredEdges M) e b) := by
  have d := h.returns clean
  have p : PartialReadings (metric Q e true) e f i :=
    ⟨d.geometric (geometric_iff.mpr h),fun a => (d.metric _ _ _ _ _ _).mp a⟩
  exact ⟨⟨_,_,_,p⟩,fun x y q t => (p.fill_iff x y q t).trans (d.metric _ _ _ _ _ _).symm,
    p.panel.recover,fun b => d.dual e b⟩
end ReciprocalPanel

theorem table_to_measures (a : InitialTable K) (compact : ¬ Pole K) (matchers : MatchingSamples K) :
    ∃ e f, let M := metric (TableEdges K) e true
           Measures M ∧ Recovery (MeasuredEdges M) e f ∧
           Agree K (Dual (MeasuredEdges M) e true) ∧ ∀ x y q t, Fill M x y q t ↔ M x y q t := by
  obtain ⟨e,f,i,b,h,_,tag,eq⟩ := complete_output a.completed
  have s : b=true := by
    cases b
    · exact False.elim (compact (tag.mpr rfl))
    · rfl
  subst b
  have p := panel_of_three h
  have kernel : RealizesKernel (TableEdges K) e f i K :=
    ⟨h,fun x y z => (eq x y z).trans (p.dual_iff true x y z)⟩
  have full := column_complete h ((samples_iff kernel).mp matchers)
  obtain ⟨m,fixed,recovery,read⟩ := p.recover_metric ((Projective.complete_iff h).mp full)
  exact ⟨e,f,m,recovery,fun x y z => (eq x y z).trans (read true x y z),fixed⟩

#print axioms from_measures
#print axioms ReciprocalPanel.measure_iff
#print axioms ReciprocalPanel.recover_metric
#print axioms table_to_measures
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
