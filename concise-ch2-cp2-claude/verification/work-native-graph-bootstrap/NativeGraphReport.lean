import NativeGraphDatum

/-! Carry the graph reconstruction at each supported level. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed Direction
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

open Generation Continuity AreaLaw OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open OrbitPlane.Polar.Reproduction.Paired
open OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance

open OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational

open OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection
open OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State






structure BootstrapReport (Q : X → X → Prop) (e f i : X) : Prop where
  prior : AntipodeReport Q e f i
  reversal : ∀ (P : X → X → Prop) a b o A, FactorGeometry P a b o → RowGraph P a b o A →
    (ReversibleReading A ↔ SymmetricLabels (GraphProduct A)) ∧
    (ReversibleReading A ↔ ∃ K, OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Measures A K)
  measured : ∀ A K : X → X → X → Prop, OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Measures A K ↔
    ∃ a b o, CompleteReading A a b o ∧ Agree K (GraphKernel A true)
  source : ∀ (K : X → X → X → Prop) a b o, Datum K a b o ↔
    ∃ A, CompleteReading A a b o ∧ Agree K (GraphKernel A true)
  projects : ∀ (K : X → X → X → Prop) a b o, Datum K a b o ↔
    GraphSolution (RowQuadrance (Touches K o) a b o) K a b o ∧
    GraphSolution (RowSpread (Touches K o) a b o) K a b o
  feedback : ∀ (A K : X → X → X → Prop) a b o, GraphSolution A K a b o →
    GraphSolution (TableQuadrance A) K a b o ∧ GraphSolution (TableSpread A) K a b o

theorem bootstrap_report (h : Three Q e f i) : BootstrapReport Q e f i :=
  ⟨antipode_report h,fun _ _ _ _ _ g v => ⟨reversal_product g v,reversal_iff_measured g v⟩,
   fun _ _ => complete_reading_iff,fun _ _ _ _ => datum_of_reading,
   fun _ _ _ _ => datum_bootstrap,fun _ _ _ _ _ => graph_fold⟩

#print axioms BootstrapReport
#print axioms bootstrap_report
end Concise.NativeIncidenceDiagram.LocalBook.Profile
