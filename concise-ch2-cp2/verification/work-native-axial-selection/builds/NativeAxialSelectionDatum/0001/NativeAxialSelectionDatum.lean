import NativeAxialSelectionSelection

/-! The phase sector is exactly the original datum admitting one quarter-turn image. The measurements return the two phases on the very same kernel incidence. -/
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

def PhaseDatum (K : X → X → X → Prop) (e f o : X) :=
  Datum K e f o ∧ ∃ i, PhaseImage (KernelEdges K) e i

structure PhaseSolution (A K : X → X → X → Prop) (e f o : X) : Prop where
  prior : IntrinsicSolution A K e f o
  selected : AxialSelection A (KernelEdges K) e f o

theorem solution_graph (d : IntrinsicSolution A K e f o) :
    Equivalent (Mutual A) (KernelEdges K) ∧ RowGraph (KernelEdges K) e f o A := by
  have g := d.observed.1.reading
  have r : Reconstructs (Mutual A) e f o K := direct_dual.mpr
    ⟨dual_tests_start.mp d.incidence,fun x y z =>
      (d.prior.exact x y z).trans (graph_kernel g.geometry g.graph true x y z)⟩
  exact ⟨r.both.1,(graph_along g.geometry g.graph r.both.1).2⟩

theorem phase_datum_iff : PhaseDatum K e f o ↔
    PhaseTests (KernelEdges K) e f o ∧ Agree K (Dual (KernelEdges K) e true) := by
  constructor
  · rintro ⟨d,i,t⟩
    obtain ⟨g,k⟩ := dual_tests_datum.mp d
    exact ⟨phase_tests_iff.mpr ⟨g,i,phase_generator d.spine d.anchor
      ((phase_image_iff d.spine d.anchor).mp t)⟩,k⟩
  rintro ⟨g,k⟩
  obtain ⟨t,i,v⟩ := phase_tests_iff.mp g
  exact ⟨dual_tests_datum.mpr ⟨t,k⟩,i,(phase_tests_generator g).mp v⟩

theorem phase_solution : PhaseSolution A K e f o ↔ PhaseReading A e f o ∧
    Agree K (GraphKernel A true) := by
  refine ⟨fun d => ⟨d.selected.test,d.prior.prior.exact⟩,?_⟩
  rintro ⟨a,k⟩
  have d := intrinsic_solution.mpr (graph_solution
    (intrinsic_reading.mp (bounded_reading.mp (phase_bounded.mp a).1)) k)
  obtain ⟨eq,v⟩ := solution_graph d
  exact ⟨d,select_axes (move_phase_tests (phase_read_iff.mp a).2 eq) v⟩

theorem admit_phase (d : IntrinsicSolution A K e f o) (k : PhaseDatum K e f o) :
    PhaseSolution A K e f o :=
  ⟨d,select_axes (phase_datum_iff.mp k).1 (solution_graph d).2⟩

theorem PhaseSolution.datum (d : PhaseSolution A K e f o) : PhaseDatum K e f o := by
  obtain ⟨i,_,_,_,_,r,_⟩ := d.selected.pair
  exact ⟨d.prior.prior.pair.1,i,(d.selected.turn i).mp ((r i).mpr (.inl rfl))⟩

theorem phase_projects :
    PhaseDatum K e f o ↔ PhaseSolution (RowQuadrance (Touches K o) e f o) K e f o ∧
      PhaseSolution (RowSpread (Touches K o) e f o) K e f o := by
  refine ⟨fun d => ?_,fun k => k.1.datum⟩
  obtain ⟨u,v⟩ := intrinsic_projects.mp d.1
  exact ⟨admit_phase u d,admit_phase v d⟩

theorem phase_fold (d : PhaseSolution A K e f o) :
    PhaseSolution (TableQuadrance A) K e f o ∧ PhaseSolution (TableSpread A) K e f o := by
  obtain ⟨u,v⟩ := intrinsic_fold d.prior
  exact ⟨admit_phase u d.datum,admit_phase v d.datum⟩

theorem phase_datum :
    PhaseDatum K e f o ↔ ∃ A, PhaseReading A e f o ∧ Agree K (GraphKernel A true) :=
  ⟨fun d => ⟨_,phase_solution.mp (phase_projects.mp d).1⟩,
   fun ⟨_,s⟩ => (phase_solution.mpr s).datum⟩

#print axioms PhaseDatum
#print axioms PhaseSolution
#print axioms solution_graph
#print axioms phase_datum_iff
#print axioms phase_solution
#print axioms admit_phase
#print axioms PhaseSolution.datum
#print axioms phase_projects
#print axioms phase_fold
#print axioms phase_datum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
