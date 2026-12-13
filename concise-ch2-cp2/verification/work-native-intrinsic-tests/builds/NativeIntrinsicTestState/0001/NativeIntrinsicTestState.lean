import NativeIntrinsicTestPair

/-! Recover the observation tests and preserve both metric domains on returning to the measured solution. -/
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

def IntrinsicReading (A : X → X → X → Prop) (e f o : X) :=
  OriginTests A e f o ∧ DilationTriple (Mutual A) e

theorem intrinsic_reading : IntrinsicReading A e f o ↔ CompleteReading A e f o :=
  (and_congr origin_iff Iff.rfl).trans dilation_complete

theorem intrinsic_datum :
    Datum K e f o ↔ ∃ A, IntrinsicReading A e f o ∧ Agree K (GraphKernel A true) :=
  datum_of_reading.trans (exists_congr fun _ => and_congr intrinsic_reading.symm Iff.rfl)

theorem intrinsic_measures :
    Measures A K ↔ ∃ a b o, IntrinsicReading A a b o ∧ Agree K (GraphKernel A true) :=
  complete_reading_iff.trans (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr intrinsic_reading.symm Iff.rfl)

structure IntrinsicSolution (A K : X → X → X → Prop) (e f o : X) : Prop where
  prior : GraphSolution A K e f o
  observed : IntrinsicReading A e f o
  incidence : DualTests (Mutual A) e f o
  recovery : PlaneRecovery (Mutual A) e f o
  symmetry : ∀ D, Transport A D ↔ Bridge (Mutual A) (Mutual A) D ∧ CentralLabels A D o
  labels : ∀ D, Transport A D → ∀ {x y u v}, D x u → D y v → ∀ s q t,
    TableMetric A s x y q t ↔ TableMetric A s u v q t

theorem intrinsic_solution : IntrinsicSolution A K e f o ↔ GraphSolution A K e f o := by
  refine ⟨fun d => d.prior,fun d => ?_⟩
  have w := intrinsic_reading.mpr d.recognized
  have g := w.1.reading
  have p := plane_from_graph g
  refine ⟨d,w,⟨p,w.2⟩,plane_recovery p,plane_symmetries p g.graph,?_⟩
  intro D b x y u v l r s q t
  have k := graph_metric g.geometry g.graph b l r s q t
  have a := g.decode.1
  cases s
  · have eq (x y : X) := (a.opposite x y q t).trans (g.geometry.arithmetic.opposite _ _ _ _)
    exact (eq x y).trans (k.trans (eq u v).symm)
  have eq (x y : X) := (a.compact x y q t).trans (g.geometry.arithmetic.compact _ _ _ _)
  exact (eq x y).trans (k.trans (eq u v).symm)

theorem intrinsic_projects :
    Datum K e f o ↔
      IntrinsicSolution (RowQuadrance (Touches K o) e f o) K e f o ∧
      IntrinsicSolution (RowSpread (Touches K o) e f o) K e f o :=
  datum_bootstrap.trans (and_congr intrinsic_solution.symm intrinsic_solution.symm)

theorem intrinsic_fold (d : IntrinsicSolution A K e f o) :
    IntrinsicSolution (TableQuadrance A) K e f o ∧ IntrinsicSolution (TableSpread A) K e f o :=
  (and_congr intrinsic_solution intrinsic_solution).mpr (graph_fold d.prior)

#print axioms IntrinsicReading
#print axioms intrinsic_reading
#print axioms intrinsic_datum
#print axioms intrinsic_measures
#print axioms IntrinsicSolution
#print axioms intrinsic_solution
#print axioms intrinsic_projects
#print axioms intrinsic_fold
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
