import NativeAxialSelectionBootstrap

/-! Carry the axial selection and its converses at each supported level. -/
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

structure AxialReport (Q : X → X → Prop) (e f i : X) : Prop where
  prior : IntrinsicTestReport Q e f i
  reciprocity : ∀ (P : X → X → Prop) a b o A, PlaneTests P a b o → RowGraph P a b o A →
    (RadialProbe P a ↔ SymmetricLabels A) ∧ (CrossLabels A P a b ∧ RayBound A P a o ↔ Abelian P a b)
  measured : ∀ A K : X → X → X → Prop, OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Measures A K ↔
    ∃ a b o, BoundedReading A a b o ∧ Agree K (GraphKernel A true)
  source : ∀ (K : X → X → X → Prop) a b o, Datum K a b o ↔
    ∃ A, BoundedReading A a b o ∧ Agree K (GraphKernel A true)
  sector : ∀ (K : X → X → X → Prop) a b o, PhaseDatum K a b o ↔
    ∃ A, PhaseReading A a b o ∧ Agree K (GraphKernel A true)
  existence : ∀ (P : X → X → Prop) a b o, PhaseTests P a b o ↔
    ∃ K, PhaseDatum K a b o ∧ Equivalent P (KernelEdges K)
  construct : ∀ (P : X → X → Prop) a b o, PhaseTests P a b o →
    PlaneRecovery P a b o ∧ Partners (Dual P a true) (Dual P a false) a b o ∧
    PhaseSolution (RowQuadrance P a b o) (Dual P a true) a b o ∧
    PhaseSolution (RowSpread P a b o) (Dual P a true) a b o ∧
    (∀ A, RowGraph P a b o A → AxialSelection A P a b o ∧
      Agree (GraphKernel A true) (Dual P a true) ∧ Agree (GraphKernel A false) (Dual P a false)) ∧
    ∀ K i j, Datum K a i j → Equivalent P (KernelEdges K) → o=j ∧ Agree K (Dual P a true)
  feedback : ∀ (A K : X → X → X → Prop) a b o, PhaseSolution A K a b o →
    PhaseSolution (TableQuadrance A) K a b o ∧ PhaseSolution (TableSpread A) K a b o ∧
    ∀ x, (TablePhase (TableQuadrance A) x ↔ TablePhase A x) ∧
      (TablePhase (TableSpread A) x ↔ TablePhase A x)

theorem axial_report (h : Three Q e f i) : AxialReport Q e f i :=
  ⟨intrinsicTest_report h,fun _ _ _ _ _ g v =>
    ⟨(radial_probe_iff g.geometry v).trans (radial_reciprocity g.geometry v),bound_iff g.geometry v⟩,
    fun _ _ => bounded_measures,fun _ _ _ _ => bounded_datum,fun _ _ _ _ => phase_datum,
    fun _ _ _ _ => OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.phase_exists,fun _ _ _ _ => phase_bootstrap,fun _ _ _ _ _ d =>
      ⟨(phase_fold d).1,(phase_fold d).2,graph_phase_fold d⟩⟩

#print axioms AxialReport
#print axioms axial_report
end Concise.NativeIncidenceDiagram.LocalBook.Profile
