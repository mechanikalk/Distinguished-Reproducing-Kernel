import NativeRechartMarked

/-! Local chart conditions recover the table motions. A strip determines a closed table at its contact relation and pivot. -/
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

def LocalCharts (K : X → X → X → Prop) (e f o : X) :=
  ChartBase (Touches K o) e f o ∧ (∀ y, ∃ z, K o y z) ∧
    (∀ a z, Radial (Touches K o) e a → Touches K o a e →
      ConstantRow K o z → Touches K o a z) ∧
    Agree K (ChartRecord K e f o)

theorem LocalCharts.test (h : LocalCharts K e f o) : ChartTest (Touches K o) e f o := by
  obtain ⟨base,filled,back,v⟩ := h
  refine ⟨⟨base,?_,fun y t => base.1 y (.inl ((v _ _ _).mpr t)),
    fun _ _ t => .inl ((v _ _ _).mpr t)⟩,?_⟩
  · intro y
    obtain ⟨_,t⟩ := filled y
    exact ⟨_,(v _ _ _).mp t⟩
  exact fun a z r k row => back a z r k (fun y => (v _ _ _).mpr (row y))

theorem local_charts : LocalCharts K e f o ↔ ChartFixed K e f o := by
  constructor
  · intro h
    have r := chart_iff.mp ⟨h.test,h.2.2.2⟩
    exact chart_datum.mpr (self_consistent.mp (r.under r.both.1))
  intro g
  exact ⟨g.1.base,g.1.2.2.2.2.1,fun a z r k row =>
    g.strip.test.2 a z r k (fun y => (g.2 _ _ _).mp (row y)),g.2⟩

theorem ChartStrip.closed (g : ChartStrip K e f o) :
    ChartFixed (ChartRecord K e f o) e f o :=
  chart_datum.mpr (self_consistent.mp (g.model.under g.model.both.1))

theorem ChartStrip.unique_pivot (g : ChartStrip K e f o) (w : ChartFixed L e i j)
    (c : Equivalent (Touches K o) (Touches L j)) :
    o=j ∧ Agree (ChartRecord K e f o) L := by
  have u := (g.model.under c).unique w.model
  exact ⟨u.1,u.2.1⟩

theorem ChartStrip.unique (g : ChartStrip K e f o) (w : ChartFixed L e f o)
    (c : Equivalent (Touches K o) (Touches L o)) : Agree (ChartRecord K e f o) L :=
  (g.unique_pivot w c).2

#print axioms LocalCharts
#print axioms LocalCharts.test
#print axioms local_charts
#print axioms ChartStrip.closed
#print axioms ChartStrip.unique_pivot
#print axioms ChartStrip.unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
