import NativeRechartEquation

/-! The shift of incidence rows and first-order transport generate the compact kernel. The seed test suffices to recover the determinant and the cubic power. -/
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

theorem chart_dual (s : Start Q e f o) : Agree (ChartVolume Q e f o) (Dual Q e true) :=
  fun x y z => (volume_recorded s.1.spine s.from_contact x y z).trans (recorded_dual s x y z)

theorem chart_model (s : Start Q e f o) :
    Reconstructs Q e f o (ChartVolume Q e f o) :=
  direct_dual.mpr ⟨s,chart_dual s⟩

theorem chart_edge (s : Start Q e f o) (x y : X) :
    ChartVolume Q e f o x y o ↔ Q x y := by
  have p := s.1.spine
  have a := s.from_contact
  have v := chart_dual s
  refine ⟨fun g => (compact_zero p a ((v _ _ _).mp g)).mp p.origin,fun k => ?_⟩
  obtain ⟨_,_,h,_⟩ := compact_value p x y
  exact (v _ _ _).mpr (p.pin ((compact_zero p a h).mpr k) ▸ h)

theorem chart_test : ChartTest Q e f o ↔ Start Q e f o := by
  refine ⟨ChartTest.start,fun s => ?_⟩
  have p := s.1.spine
  refine ⟨⟨chart_base p,fun y => ⟨e,chart_seed p (generated_stable Q e f).seed y⟩,
     fun _ h => p.origin _ ((chart_edge s _ _).mp h),fun _ _ => (chart_edge s _ _).mp⟩,?_⟩
  intro a z _ k h
  have u := (compact_row p s.from_contact o z).mp (fun y => (chart_dual s _ _ _).mp (h y))
  exact u.2.symm ▸ k

theorem chart_iff : ChartTest Q e f o ∧ Agree K (ChartVolume Q e f o) ↔
    Reconstructs Q e f o K := by
  refine ⟨fun ⟨t,g⟩ => (chart_model t.start).replace g,fun r => ?_⟩
  obtain ⟨s,v⟩ := direct_dual.mp r
  exact ⟨chart_test.mpr s,fun x y z => (v x y z).trans (chart_dual s x y z).symm⟩

theorem chart_graphs (s : ChartTest Q e f o) :
    Agree (ChartVolume Q e f o) (MovementCell Q e f o) :=
  fun x y z => (chart_dual s.start x y z).trans (movement_cell s.1.spine _ _ _).symm

theorem chart_area (t : ChartTest Q e f o) :
    Agree (Exterior Q e f o) (Area Q e f) ∧ Agree (ChartVolume Q e f o) (Volume Q e f) :=
  ⟨fun x y z => (exterior_iff t.1.spine x y z).trans (generated_area t.1.spine t.start.2.1 x y z),
    fun x y z => (volume_recorded t.1.spine t.1.anchor x y z).trans (recorded_volume t.start x y z)⟩

#print axioms chart_dual
#print axioms chart_model
#print axioms chart_edge
#print axioms chart_test
#print axioms chart_iff
#print axioms chart_graphs
#print axioms chart_area
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
