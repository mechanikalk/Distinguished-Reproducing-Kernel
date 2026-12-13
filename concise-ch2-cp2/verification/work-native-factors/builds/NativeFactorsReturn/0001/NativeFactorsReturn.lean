import NativeFactorsMeasure

/-! One row bound on the reconstructed table reconciles every candidate frame. The unique unit of a live reading is a conclusion. -/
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

theorem measure_channel (h : MeasureFrame A e f o)
    (m : RowBound (MeasureRead A LiftTable) b j) :
    Agree (MeasureRead A RowQuadrance) (quadrance (Flow.Contact A) e true) ∧
    Agree (MeasureRead A RowSpread) (spread (Flow.Contact A) e true) := by
  obtain ⟨_,rfl,rfl⟩ := h.pin m
  constructor
  · intro x y z
    constructor
    · rintro ⟨_,_,_,v,t,k⟩
      obtain ⟨_,_,rfl⟩ := MeasureFrame.pin v m
      exact ⟨t,(v.2.arithmetic.compact _ _ _ _).mp k⟩
    rintro ⟨t,k⟩
    exact ⟨_,_,_,h,t,(h.2.arithmetic.compact _ _ _ _).mpr k⟩
  intro x y z
  constructor
  · rintro ⟨_,_,_,v,t,k⟩
    obtain ⟨_,_,rfl⟩ := MeasureFrame.pin v m
    exact ⟨t,(v.2.arithmetic.compact _ _ _ _).mp k⟩
  rintro ⟨t,k⟩
  exact ⟨_,_,_,h,t,(h.2.arithmetic.compact _ _ _ _).mpr k⟩

theorem MeasureReturn.decode (h : MeasureReturn A) (l : LiveReading A) :
    ∃ e f o, ChartFrame A e f o ∧ RowGraph (Flow.Contact A) e f o A := by
  obtain ⟨g,b,j,m⟩ := h
  obtain ⟨x,y,z,k⟩ := l
  have frame : ∃ e f o, MeasureFrame A e f o := by
    rcases g with t|t <;> obtain ⟨_,_,_,u,_⟩ := (t x y z).mp k <;> exact ⟨_,_,_,u⟩
  obtain ⟨_,_,_,r⟩ := frame
  obtain ⟨q,t⟩ := measure_channel r m
  have d := motion_test.mpr (r.pin m).1
  have v := (motion_channel (A:=A) d.marked).mpr
    (g.imp (fun u x y z => (u x y z).trans (q _ _ _)) (fun u x y z => (u x y z).trans (t _ _ _)))
  exact ⟨_,_,_,chart_frame.mpr (reading_frame d v),(row_graph r.2.sample).mpr v⟩

theorem measure_bound (h : ChartFrame A e f o) : RowBound (MeasureRead A LiftTable) e o := by
  have s := h.2.start
  have eq := measure_volume h
  intro x z k
  obtain ⟨u,_,_,t,m⟩ := (eq _ _ _).mp k
  obtain rfl := (h.1 u).mp ((t.1 _).mpr rfl)
  exact ((bound_row s.1.spine s.from_contact (chart_dual t.2.start) _ _).mpr ⟨rfl,rfl⟩) x z m

theorem MeasureReturn.of_rows (c : ChartFrame A e f o) (v : RowReturn A) : MeasureReturn A :=
  ⟨v.imp (fun r x y z => (r x y z).trans (measure_read c _ _ _ _).symm)
    (fun r x y z => (r x y z).trans (measure_read c _ _ _ _).symm),_,_,measure_bound c⟩

theorem measure_return : LiveReading A ∧ MeasureReturn A ↔ LiveReading A ∧ RowReturn A := by
  constructor
  · rintro ⟨l,h⟩
    obtain ⟨_,_,_,c,v⟩ := h.decode l
    exact ⟨l,((chart_model c.2.start).from_graph v).fixed⟩
  rintro ⟨l,h⟩
  obtain ⟨_,_,_,r⟩ := row_bootstrap.mp ⟨l,h⟩
  exact ⟨l,MeasureReturn.of_rows r.recovered.frame h⟩

#print axioms measure_channel
#print axioms MeasureReturn.decode
#print axioms measure_bound
#print axioms MeasureReturn.of_rows
#print axioms measure_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
