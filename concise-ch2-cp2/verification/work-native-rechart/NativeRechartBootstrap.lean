import NativeRechartReturn

/-! A single occupied measurement graph which reproduces itself suffices. Reapplying the operation recovers exactly the same labels. -/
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

def RowRebuild (K : X → X → X → Prop) (x y z : X) :=
  ∃ A, FromRows K A ∧ ChartRead A ChartVolume x y z

theorem row_rebuild (K : X → X → X → Prop) : Agree (RowRebuild K) (Recharted K) :=
  fun _ _ _ => exists_congr fun _ => and_congr from_rows Iff.rfl

theorem row_fixed : Agree K (RowRebuild K) ↔ Agree K (Recharted K) :=
  ⟨fun h x y z => (h x y z).trans (row_rebuild _ _ _ _),
    fun h x y z => (h x y z).trans (row_rebuild _ _ _ _).symm⟩

theorem row_readings : FromRows K A ↔ FromRows (RowRebuild K) A := by
  have recover {e f o : X} (t : Extracts K e f o) :
      Reconstructs (Touches K o) e f o (RowRebuild K) := t.rechart.replace (row_rebuild K)
  refine from_rows.trans (chart_projects.trans
    (Iff.trans ?_ (from_rows.trans chart_projects).symm))
  constructor
  · rintro ⟨_,_,_,t,g⟩
    exact (recover t).projects.mpr g
  intro v
  have d := v
  obtain ⟨a,_,j,w,_⟩ := d
  obtain ⟨_,g,_⟩ := (w.1 j a).mpr ⟨rfl,rfl⟩ j
  obtain ⟨_,_,_,t,_⟩ := chart_projects.mp (from_rows.mp g)
  exact t.projects.mpr ((recover t).projects.mp v)

theorem row_idempotent (K : X → X → X → Prop) :
    Agree (RowRebuild K) (RowRebuild (RowRebuild K)) :=
  fun _ _ _ => exists_congr fun _ => and_congr row_readings Iff.rfl

theorem row_unique (u : FromRows K A) (v : FromRows L A)
    (g : Agree L (RowRebuild L)) : Agree (RowRebuild K) L :=
  fun x y z => (row_rebuild K x y z).trans
    (rechart_unique (from_rows.mp u) (from_rows.mp v) (row_fixed.mp g) x y z)

theorem row_bootstrap : LiveReading A ∧ RowReturn A ↔
    ∃ e f o, RowArithmetic (Flow.Contact A) e f o (ChartRead A ChartVolume) A := by
  refine ⟨fun ⟨l,g⟩ => ?_,fun ⟨_,_,_,d⟩ => ⟨d.recovered.live,d.fixed⟩⟩
  obtain ⟨e,f,o,m,v⟩ := cell_fixed.mp ⟨l,row_return.mp g⟩
  have r := reading_frame m v
  have h : Reconstructs (Flow.Contact A) e f o (FromCells A MovementCell) :=
    direct_dual.mpr ⟨motion_test.mp m,r.read _ _ (fun s => movement_cell s.1.spine)⟩
  exact ⟨_,_,_,(h.replace (read_volume A)).from_graph
    ((row_graph (chart_frame.mpr r).2.1).mpr v)⟩

#print axioms RowRebuild
#print axioms row_rebuild
#print axioms row_fixed
#print axioms row_readings
#print axioms row_idempotent
#print axioms row_unique
#print axioms row_bootstrap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
