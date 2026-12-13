import NativeFactorsArithmetic

/-! Read a single measurement table using only its contact relation and a candidate unit. No arithmetic law enters the frame test. -/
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

def MeasureFrame (A : X → X → X → Prop) (e f o : X) :=
  Flow.UnitMark A e ∧ FactorGeometry (Flow.Contact A) e f o

def MeasureRead (A : X → X → X → Prop)
    (op : (X → X → Prop) → X → X → X → X → X → X → Prop) (x y z : X) :=
  ∃ e f o, MeasureFrame A e f o ∧ op (Flow.Contact A) e f o x y z

def MeasureInverse (A : X → X → X → Prop) (x y : X) :=
  ∃ e f o, MeasureFrame A e f o ∧ FactorTimes (Flow.Contact A) e f o x y e

def MeasureReturn (A : X → X → X → Prop) :=
  (Agree A (MeasureRead A RowQuadrance) ∨ Agree A (MeasureRead A RowSpread)) ∧
  ∃ b j, RowBound (MeasureRead A LiftTable) b j

theorem MeasureFrame.pin (h : MeasureFrame A e f o)
    (m : RowBound (MeasureRead A LiftTable) b j) :
    Start (Flow.Contact A) e f o ∧ j=o ∧ b=e :=
  (bound_lift h.2 b j).mp (fun _ _ k => m _ _ ⟨_,_,_,h,k⟩)

theorem ChartFrame.measure (h : ChartFrame A e f o) : MeasureFrame A e f o :=
  ⟨(h.1 _).mpr rfl,factor_geometry h.2.start⟩

theorem measure_frames (h : ChartFrame A e f o) :
    MeasureFrame A a b j ↔ ChartFrame A a b j := by
  refine ⟨fun t => ?_,ChartFrame.measure⟩
  obtain rfl := (h.1 a).mp t.1
  exact ⟨h.1,chart_test.mpr ⟨weak_sketch_iff.mpr t.2.spine,h.2.start.2⟩⟩

theorem measure_read (h : ChartFrame A e f o)
    (op : (X → X → Prop) → X → X → X → X → X → X → Prop) :
    Agree (MeasureRead A op) (ChartRead A op) :=
  fun _ _ _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr (measure_frames h) Iff.rfl

theorem measure_volume (h : ChartFrame A e f o) :
    Agree (MeasureRead A LiftTable) (ChartRead A ChartVolume) := by
  intro x y z
  constructor
  · rintro ⟨_,_,_,t,k⟩
    exact ⟨_,_,_,(measure_frames h).mp t,(lift_volume t.2.spine t.2.anchor _ _ _).mp k⟩
  rintro ⟨_,_,_,t,k⟩
  exact ⟨_,_,_,ChartFrame.measure t,(lift_volume t.2.1.spine t.2.1.anchor _ _ _).mpr k⟩

#print axioms MeasureFrame
#print axioms MeasureRead
#print axioms MeasureInverse
#print axioms MeasureReturn
#print axioms MeasureFrame.pin
#print axioms ChartFrame.measure
#print axioms measure_frames
#print axioms measure_read
#print axioms measure_volume
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
