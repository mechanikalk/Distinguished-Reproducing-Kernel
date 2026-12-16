import NativeHomogeneousBootstrap

/-! Return the measurement and reconstruction theorems to the earlier support criterion. The reverse direction retains three independent obligations. -/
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

theorem spread_support : Three Q e f i ∧ Sweep Q e ↔
    (∃ o, MeasuredPlane Q e f o) ∧ PhaseImage Q e i ∧
      OrbitPlane.Contact Q e f ∧ Continuity.Cover Q e ∧ Settled Q e := by
  apply coordinate_support.trans
  constructor
  · rintro ⟨⟨o,c⟩,rest⟩
    obtain ⟨g,p⟩ := measured_coordinates.mpr c
    exact ⟨⟨o,g⟩,p,rest⟩
  rintro ⟨⟨o,g⟩,p,rest⟩
  exact ⟨⟨o,measured_coordinates.mp ⟨g,p⟩⟩,rest⟩

structure SpreadReport (Q : X → X → Prop) (e f i : X) : Prop where
  prior : TriangleReport Q e f i
  recover : Sweep Q e → ∃ o, MeasuredPlane Q e f o ∧ PhaseImage Q e i ∧ MeasuredSolution Q e f o
  incidence : ∀ (P : X → X → Prop) a b o, MeasuredPlane P a b o ↔ MeasuredSolution P a b o
  returns : ∀ (P : X → X → Prop) a b o, PlaneTests P a b o →
    (GeometricReturn P a b o ↔ RadialInvariance P)
  joint : ∀ (K : X → X → X → Prop) a b o, JointTest K a b o ↔ Datum K a b o
  witnesses : ∀ (K : X → X → X → Prop) a b o, JointTest K a b o ↔ MeasuredTable K a b o
  fold : ∀ (K : X → X → X → Prop) a b o, JointTest K a b o →
    let P := KernelEdges K
    MeasuredSolution P a b o ∧ Agree K (SpreadKernel P a b o) ∧
      CalibratedColumn P K a ∧ PreservesKernel P K ∧
      ∀ A, ShearGraph P a b o A → Agree K (GraphKernel A true)

theorem spread_report (h : Three Q e f i) : SpreadReport Q e f i := by
  refine ⟨triangle_report h,?_,fun _ _ _ _ => measured_solution,fun _ _ _ _ => measured_symmetry,
    fun _ _ _ _ => joint_datum,fun _ _ _ _ => joint_measured,fun _ _ _ _ => joint_spread_recovery⟩
  intro s
  obtain ⟨⟨o,g⟩,p,_⟩ := spread_support.mp ⟨h,s⟩
  exact ⟨o,g,p,spread_bootstrap g⟩

#print axioms spread_support
#print axioms SpreadReport
#print axioms spread_report
end Concise.NativeIncidenceDiagram.LocalBook.Profile
