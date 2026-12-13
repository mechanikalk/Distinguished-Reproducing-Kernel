import NativeAxialSelectionStabilizer

/-! Recognition from one compact measurement table. The general criterion covers real as well as complex cases. The oriented test also recovers a generator. -/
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

def BoundedReading (A : X → X → X → Prop) (e f o : X) :=
  OriginTests A e f o ∧ RadialLabels A (Mutual A) e o ∧ RayBound A (Mutual A) e o

def PhaseReading (A : X → X → X → Prop) (e f o : X) :=
  OriginTests A e f o ∧ RadialLabels A (Mutual A) e o ∧ TriangleTest A (Mutual A) e o

theorem bounded_reading : BoundedReading A e f o ↔ IntrinsicReading A e f o := by
  have step (g : OriginTests A e f o) :
      RadialLabels A (Mutual A) e o ∧ RayBound A (Mutual A) e o ↔ DilationTriple (Mutual A) e := by
    have h := g.reading.geometry
    have v := g.reading.graph
    exact (and_congr ((radial_reciprocity h v).trans (cross_iff h v).symm) Iff.rfl).trans
      ((bound_iff h v).trans (dilation_abelian h.spine h.anchor).symm)
  exact ⟨fun g => ⟨g.1,(step g.1).mp g.2⟩,fun g => ⟨g.1,(step g.1).mpr g.2⟩⟩

theorem phase_read_iff :
    PhaseReading A e f o ↔ OriginTests A e f o ∧ PhaseTests (Mutual A) e f o := by
  constructor
  · rintro ⟨g,s,t⟩
    have p := g.reading
    exact ⟨g,plane_from_graph p,(radial_probe_iff p.geometry p.graph).mpr s,
      (triangle_iff p.geometry p.graph).mp t⟩
  rintro ⟨g,_,r,t⟩
  have p := g.reading
  exact ⟨g,(radial_probe_iff p.geometry p.graph).mp r,(triangle_iff p.geometry p.graph).mpr t⟩

theorem phase_bounded :
    PhaseReading A e f o ↔ BoundedReading A e f o ∧ ∃ i, Generator (Mutual A) e i := by
  refine phase_read_iff.trans ?_
  constructor
  · rintro ⟨g,k⟩
    obtain ⟨⟨_,t⟩,a⟩ := phase_tests_iff.mp k
    exact ⟨bounded_reading.mpr ⟨g,t⟩,a⟩
  rintro ⟨v,a⟩
  obtain ⟨g,t⟩ := bounded_reading.mp v
  exact ⟨g,phase_tests_iff.mpr ⟨⟨plane_from_graph g.reading,t⟩,a⟩⟩

theorem bounded_datum :
    Datum K e f o ↔ ∃ A, BoundedReading A e f o ∧ Agree K (GraphKernel A true) :=
  intrinsic_datum.trans (exists_congr fun _ => and_congr bounded_reading.symm Iff.rfl)

theorem bounded_measures :
    Measures A K ↔ ∃ e f o, BoundedReading A e f o ∧ Agree K (GraphKernel A true) :=
  intrinsic_measures.trans (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr bounded_reading.symm Iff.rfl)

#print axioms BoundedReading
#print axioms PhaseReading
#print axioms bounded_reading
#print axioms phase_read_iff
#print axioms phase_bounded
#print axioms bounded_datum
#print axioms bounded_measures
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
