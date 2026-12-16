import NativeTrianglePlane
import NativeTriangleReturn

/-! Reconstruct the same coefficients, column return and symmetry from either projection. Both outcomes agree pointwise for each of the two possible orientations. -/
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
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}


def CoordinateReading (A : X → X → X → Prop) (e f o : X) :=
  OriginTests A e f o ∧ ∃ i, TriangleFrame A (Mutual A) e o i

theorem coordinate_reading : CoordinateReading A e f o ↔ PhaseReading A e f o := by
  refine Iff.trans ?_ phase_read_iff.symm
  exact ⟨fun ⟨g,t⟩ => ⟨g,(frames_iff g.reading.geometry g.reading.graph).mp t⟩,
    fun ⟨g,t⟩ => ⟨g,(frames_iff g.reading.geometry g.reading.graph).mpr t⟩⟩

theorem coordinate_solution : PhaseSolution A K e f o ↔
    CoordinateReading A e f o ∧ Agree K (GraphKernel A true) :=
  phase_solution.trans (and_congr coordinate_reading.symm Iff.rfl)

theorem coordinate_datum : PhaseDatum K e f o ↔
    ∃ A, CoordinateReading A e f o ∧ Agree K (GraphKernel A true) :=
  phase_datum.trans (exists_congr fun _ => and_congr coordinate_reading.symm Iff.rfl)

theorem solution_plane (d : PhaseSolution A K e f o) :
    TablePhase A i ↔ CoordinatePlane A (KernelEdges K) e f o i := by
  have v := (solution_graph d.prior).2
  have g := (phase_datum_iff.mp d.datum).1
  have h := g.1.geometry
  exact ⟨fun t => coordinate_plane h v ((frame_phase h v).mpr ⟨g,t⟩),
    fun u => ((frame_phase h v).mp u.frame).2⟩

theorem coordinate_agreement (d : PhaseSolution A K e f o) (l : PhaseSolution B K e f o)
    (t : TablePhase A i) :
    TablePhase B i ∧ ∀ x a b, TableCoordinates A i x a b ↔ TableCoordinates B i x a b := by
  have tb := (l.selected.turn i).mpr ((d.selected.turn i).mp t)
  have a := (solution_plane d).mp t
  have b := (solution_plane l).mp tb
  exact ⟨tb,fun x u v => (a.reading x u v).trans (b.reading x u v).symm⟩

theorem coordinate_fold (d : PhaseSolution A K e f o) (t : TablePhase A i) :
    ReproducesColumn K e f o ∧ PreservesKernel (KernelEdges K) K ∧
    CoordinatePlane (TableQuadrance A) (KernelEdges K) e f o i ∧
    CoordinatePlane (TableSpread A) (KernelEdges K) e f o i ∧
    ∀ x a b, (TableCoordinates A i x a b ↔ TableCoordinates (TableQuadrance A) i x a b) ∧
      (TableCoordinates A i x a b ↔ TableCoordinates (TableSpread A) i x a b) := by
  have k := reproduces_datum.mpr d.datum.1
  obtain ⟨u,v⟩ := phase_fold d
  obtain ⟨q,g⟩ := coordinate_agreement d u t
  obtain ⟨s,r⟩ := coordinate_agreement d v t
  exact ⟨k,returns_kernel k,(solution_plane u).mp q,(solution_plane v).mp s,
    fun x a b => ⟨g x a b,r x a b⟩⟩

#print axioms CoordinateReading
#print axioms coordinate_reading
#print axioms coordinate_solution
#print axioms coordinate_datum
#print axioms solution_plane
#print axioms coordinate_agreement
#print axioms coordinate_fold
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
