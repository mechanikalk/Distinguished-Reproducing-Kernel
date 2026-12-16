import NativeGraphComplete

/-! Fold the reconstructed operations and both signed kernels back into a presentation of the datum. The forward proof uses only the datum. Both projections are generated inside the proof. -/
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

structure GraphSolution (A K : X → X → X → Prop) (e f o : X) : Prop where
  recognized : CompleteReading A e f o
  exact : Agree K (GraphKernel A true)
  pair : Partners K (GraphKernel A false) e f o
  arithmetic : AntipodeArithmetic A (Detected A) e f o
  commute : SymmetricLabels (GraphProduct A)
  returns : Agree (TableReturn A) A
  measures : Measures A K
  unique : ∀ L, Measures A L → Agree K L

theorem graph_solution (d : CompleteReading A e f o) (k : Agree K (GraphKernel A true)) :
    GraphSolution A K e f o := by
  obtain ⟨⟨g,v⟩,r⟩ := d
  have m := reading_measures g v r k
  exact ⟨⟨⟨g,v⟩,r⟩,k,regenerate g.spine g.anchor ((reversal_scalar g v).mp r)
      (fun x y z => (k x y z).trans (graph_kernel g v true x y z)) (graph_kernel g v false),
    antipode_decoder g v,(reversal_product g v).mp r,projection_return g v,m,fun _ => measure_unique m⟩

theorem datum_projects (h : Datum K e f o) (vA : RowGraph (Touches K o) e f o A) :
    GraphSolution A K e f o := by
  have d := factors_datum.mpr h
  have g := d.admitted.2
  have r := (reversal_start g vA).mpr (geometry_test.mp ⟨g,d.common⟩)
  exact graph_solution (reading_complete g vA r)
    (measure_unique ((d.exactly A).mpr vA) (reading_measures g vA r (fun _ _ _ => Iff.rfl)))

theorem datum_bootstrap :
    Datum K e f o ↔
      GraphSolution (RowQuadrance (Touches K o) e f o) K e f o ∧
      GraphSolution (RowSpread (Touches K o) e f o) K e f o :=
  ⟨fun h => ⟨datum_projects h (.inl fun _ _ _ => Iff.rfl),
    datum_projects h (.inr fun _ _ _ => Iff.rfl)⟩,fun d => d.1.pair.1⟩

theorem datum_of_reading :
    Datum K e f o ↔ ∃ A, CompleteReading A e f o ∧ Agree K (GraphKernel A true) :=
  ⟨fun h => let s := (datum_bootstrap.mp h).1; ⟨_,s.recognized,s.exact⟩,
    fun ⟨_,r,k⟩ => (graph_solution r k).pair.1⟩

theorem graph_fold (d : GraphSolution A K e f o) :
    GraphSolution (TableQuadrance A) K e f o ∧ GraphSolution (TableSpread A) K e f o := by
  have g := d.recognized.1.1
  have v := d.recognized.1.2
  have s := (reversal_start g v).mpr d.recognized.2
  have r : Reconstructs (Detected A) e f o K := direct_dual.mpr
    ⟨s,fun x y z => (d.exact x y z).trans (graph_kernel g v true x y z)⟩
  have step {B} (p : RowGraph (Detected A) e f o B) : GraphSolution B K e f o := by
    have t := (reversal_start g p).mpr s
    exact graph_solution (reading_complete g p t)
      (measure_unique (r.measures.mpr p) (reading_measures g p t (fun _ _ _ => Iff.rfl)))
  exact ⟨step (.inl d.arithmetic.quadrance),step (.inr d.arithmetic.spread)⟩

#print axioms GraphSolution
#print axioms graph_solution
#print axioms datum_projects
#print axioms datum_bootstrap
#print axioms datum_of_reading
#print axioms graph_fold
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
