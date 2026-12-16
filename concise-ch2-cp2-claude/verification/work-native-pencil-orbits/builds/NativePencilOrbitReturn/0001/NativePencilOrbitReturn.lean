import NativePencilOrbitPair
import NativePencilOrbitRing

/-! Recover the two area readings, all seven operation graphs and both signed tables from incidences. Compare the result with each candidate table. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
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
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def Readings (Q : X → X → Prop) (e f : X) (A : X → X → X → Prop) :=
  Builds Q e f A ∧
  ∀ o, Origin Q o → Paired (FromMetric A true) (FromMetric A false) e f o

def Recovered (Q : X → X → Prop) (e f o : X) :=
  RingLaws Q e f o ∧ (∀ x, ¬ Q x x) ∧
  (∀ x y, ∃ q t, GramAreas Q e f true x y q t ∧
      ∀ a b, GramAreas Q e f true x y a b → a=q ∧ b=t) ∧
  Readings Q e f (AreaQuadrance Q e f true) ∧ Readings Q e f (AreaSpread Q e f true) ∧
  (∀ x y, Radial Q e x → Mark Q e y → AxisValue Q e (AreaPower Q e f x y)) ∧
  Paired (SignedRatio Q e f true) (SignedRatio Q e f false) e f o

theorem Drawing.readings (d : Drawing Q e f o) (c : Flow.Channel Q e A) :
    Readings Q e f A :=
  ⟨builds ((planar_iff.mp d.plane).mobile d.spine.origin) c,fun _ h =>
    (drawing_iff.mpr ⟨d.plane,h⟩).decode c⟩

theorem Drawing.recover (d : Drawing Q e f o) : Recovered Q e f o := by
  have m := (planar_iff.mp d.plane).mobile d.spine.origin
  obtain ⟨_,_,measure,power,_⟩ := bootstrap_areas d.plane
  exact ⟨d.spine.ring,m.bootstrap.clean,measure,
    d.readings (.inl (gram_quadrance m.panel true)),
    d.readings (.inr (gram_spread m.panel true)),power,d.ratios⟩

theorem CompactData.recover (h : CompactData K e f o) :
    Recovered (KernelEdges K) e f o := h.drawing.recover

theorem Paired.replay (h : Paired K L e f o) :
    let Q := KernelEdges K
    Recovered Q e f o ∧ AreaReplay Q e true K ∧ AreaReplay Q e false L ∧
    Agree K (Recompute K) ∧ Agree L (Recompute L) ∧
    (∀ A, Flow.Channel Q e A → Agree K (FromMetric A true) ∧ Agree L (FromMetric A false)) ∧
    State K ∧ State L ∧ ¬ Pole K ∧ Pole L := by
  obtain ⟨ho,d,a,b⟩ := paired_iff.mp h
  have m := (planar_iff.mp d).mobile ho
  exact ⟨h.1.recover,area_replay m a,area_replay m b,(recognize m.panel a).again,
    (recognize m.panel b).again,fun _ c => ⟨fun x y z =>
      (a x y z).trans (from_metric m c true x y z).symm,fun x y z =>
      (b x y z).trans (from_metric m c false x y z).symm⟩,
    state_iff.mpr (raw_iff.mpr ⟨_,_,_,_,true,m,a⟩),
    state_iff.mpr (raw_iff.mpr ⟨_,_,_,_,false,m,b⟩),
    fun t => Bool.noConfusion ((area_sign m a).mp t),(area_sign m b).mpr rfl⟩

theorem Paired.separate (h : Paired K L e f o) : ¬ Agree K L := by
  have t := h.replay.2.2.2.2.2.2.2.2
  exact fun eq => t.1 (eq.pole.mpr t.2)

#print axioms Readings
#print axioms Recovered
#print axioms Drawing.readings
#print axioms Drawing.recover
#print axioms CompactData.recover
#print axioms Paired.replay
#print axioms Paired.separate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
