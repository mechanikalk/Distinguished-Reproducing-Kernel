import NativeFactorsReturn

/-! Classify all surviving readings by the two geometric projections. Each reconstructs the full labelled table and both arithmetic directions. -/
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

def LiftPartner (Q : X → X → Prop) (e f o : X) :=
  Predecessor Q e f o (LiftTable Q e f o)

def Measures (A K : X → X → X → Prop) :=
  LiveReading A ∧ MeasureReturn A ∧ Agree (MeasureRead A LiftTable) K

theorem measure_partner (h : ChartFrame A e f o) :
    Agree (MeasureRead A LiftPartner) (ChartRead A ChartPartner) := by
  intro x y z
  refine (measure_read h _ _ _ _).trans ?_
  constructor
  · rintro ⟨_,_,_,t,k|⟨_,r,k⟩⟩
    · exact ⟨_,_,_,t,.inl k⟩
    exact ⟨_,_,_,t,.inr ⟨_,r,(lift_volume t.2.1.spine t.2.1.anchor _ _ _).mp k⟩⟩
  rintro ⟨_,_,_,t,k|⟨_,r,k⟩⟩
  · exact ⟨_,_,_,t,.inl k⟩
  exact ⟨_,_,_,t,.inr ⟨_,r,(lift_volume t.2.1.spine t.2.1.anchor _ _ _).mpr k⟩⟩

theorem measures_iff : Measures A K ↔ ReadsTable A K := by
  constructor
  · rintro ⟨l,h,g⟩
    obtain ⟨_,_,_,t,_⟩ := h.decode l
    exact ⟨l,row_return.mp (measure_return.mp ⟨l,h⟩).2,fun x y z =>
      (read_volume A x y z).symm.trans ((measure_volume t _ _ _).symm.trans (g _ _ _))⟩
  rintro ⟨l,h,g⟩
  have r := (measure_return.mpr ⟨l,row_return.mpr h⟩).2
  obtain ⟨_,_,_,t,_⟩ := r.decode l
  exact ⟨l,r,fun x y z => (measure_volume t x y z).trans ((read_volume _ _ _ _).trans (g _ _ _))⟩

theorem Reconstructs.measures (h : Reconstructs Q e f o K) :
    Measures A K ↔ RowGraph Q e f o A :=
  measures_iff.trans (h.reads.trans (row_graph (chart_iff.mpr h).1.1).symm)

theorem measure_unique (h : Measures A K) (g : Measures A L) : Agree K L :=
  fun x y z => (h.2.2 x y z).symm.trans (g.2.2 x y z)

#print axioms LiftPartner
#print axioms Measures
#print axioms measure_partner
#print axioms measures_iff
#print axioms Reconstructs.measures
#print axioms measure_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
