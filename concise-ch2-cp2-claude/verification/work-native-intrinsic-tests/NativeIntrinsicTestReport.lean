import NativeIntrinsicTestReturn

/-! Carry the geometric construction and recovery at each supported level. -/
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

structure IntrinsicTestReport (Q : X → X → Prop) (e f i : X) : Prop where
  prior : BootstrapReport Q e f i
  plane : ∀ (P : X → X → Prop) a b o, PlaneTests P a b o ↔ PlaneRecovery P a b o
  symmetry : ∀ (P : X → X → Prop) a b o A, PlaneTests P a b o → RowGraph P a b o A →
    ∀ D, Transport A D ↔ Bridge P P D ∧ CentralLabels A D o
  existence : ∀ (P : X → X → Prop) a b o, DualTests P a b o ↔
    ∃ K, Datum K a b o ∧ Equivalent P (KernelEdges K)
  construct : ∀ (P : X → X → Prop) a b o, DualTests P a b o →
    PlaneRecovery P a b o ∧ Partners (Dual P a true) (Dual P a false) a b o ∧
    IntrinsicSolution (RowQuadrance P a b o) (Dual P a true) a b o ∧
    IntrinsicSolution (RowSpread P a b o) (Dual P a true) a b o ∧
    (∀ A, RowGraph P a b o A → Agree (GraphKernel A false) (Dual P a false)) ∧
    ∀ K i j, Datum K a i j → Equivalent P (KernelEdges K) → o=j ∧ Agree K (Dual P a true)
  measured : ∀ A K : X → X → X → Prop, OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Measures A K ↔
    ∃ a b o, IntrinsicReading A a b o ∧ Agree K (GraphKernel A true)
  source : ∀ (K : X → X → X → Prop) a b o, Datum K a b o ↔
    ∃ A, IntrinsicReading A a b o ∧ Agree K (GraphKernel A true)
  projects : ∀ (K : X → X → X → Prop) a b o, Datum K a b o ↔
    IntrinsicSolution (RowQuadrance (Touches K o) a b o) K a b o ∧
    IntrinsicSolution (RowSpread (Touches K o) a b o) K a b o
  feedback : ∀ (A K : X → X → X → Prop) a b o, IntrinsicSolution A K a b o →
    IntrinsicSolution (TableQuadrance A) K a b o ∧ IntrinsicSolution (TableSpread A) K a b o

theorem intrinsicTest_report (h : Three Q e f i) : IntrinsicTestReport Q e f i :=
  ⟨bootstrap_report h,fun _ _ _ _ => plane_recovered,fun _ _ _ _ _ => plane_symmetries,
    fun _ _ _ _ => tests_exist,fun _ _ _ _ => projective_bootstrap,
    fun _ _ => intrinsic_measures,fun _ _ _ _ => intrinsic_datum,
    fun _ _ _ _ => intrinsic_projects,fun _ _ _ _ _ => intrinsic_fold⟩

#print axioms IntrinsicTestReport
#print axioms intrinsicTest_report
end Concise.NativeIncidenceDiagram.LocalBook.Profile
