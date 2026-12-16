import NativeRechartFold

/-! A second application preserves every reading and every operation. Uniqueness is relative to a common projective measurement. -/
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

theorem Extracts.rechart (t : Extracts K e f o) :
    Reconstructs (Touches K o) e f o (Recharted K) :=
  t.recover.replace (recharted K)

theorem rechart_readings : ChartProjects K A ↔ ChartProjects (Recharted K) A := by
  refine chart_projects.trans (Iff.trans ?_ chart_projects.symm)
  constructor
  · rintro ⟨_,_,_,t,g⟩
    exact t.rechart.projects.mpr g
  intro v
  have d := v
  obtain ⟨a,_,j,w,_⟩ := d
  obtain ⟨_,g,_⟩ := (w.1 j a).mpr ⟨rfl,rfl⟩ j
  obtain ⟨_,_,_,t,_⟩ := chart_projects.mp g
  exact t.projects.mpr (t.rechart.projects.mp v)

theorem rechart_repeat (K : X → X → X → Prop) :
    (∀ op, Agree (ChartFold K op) (ChartFold (Recharted K) op)) ∧
      ∀ x y, ChartFoldInverse K x y ↔ ChartFoldInverse (Recharted K) x y :=
  ⟨fun _ _ _ _ => exists_congr fun _ => and_congr rechart_readings Iff.rfl,
    fun _ _ => exists_congr fun _ => and_congr rechart_readings Iff.rfl⟩

theorem rechart_idempotent (K : X → X → X → Prop) :
    Agree (Recharted K) (Recharted (Recharted K)) := (rechart_repeat K).1 ChartVolume

theorem rechart_unique (u : ChartProjects K A) (v : ChartProjects L A)
    (g : Agree L (Recharted L)) : Agree (Recharted K) L :=
  common_fixed (chart_projects.mp (rechart_readings.mp u)) (chart_projects.mp v)
    (chart_exact.mp (rechart_idempotent K)) (chart_exact.mp g)

theorem rechart_used : LiveReading (Recharted K) ↔ ∃ A, ChartProjects K A := by
  refine ⟨fun ⟨_,_,_,_,g,_⟩ => ⟨_,g⟩,?_⟩
  rintro ⟨A,g⟩
  obtain ⟨x,y,z,m⟩ := project_live.mpr ⟨A,chart_projects.mp g⟩
  exact ⟨_,_,_,(recharted K x y z).mpr m⟩

theorem rechart_null (n : ¬ LiveReading K) : Agree K (Recharted K) :=
  chart_exact.mpr (null_rebuild n)

#print axioms Extracts.rechart
#print axioms rechart_readings
#print axioms rechart_repeat
#print axioms rechart_idempotent
#print axioms rechart_unique
#print axioms rechart_used
#print axioms rechart_null
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
