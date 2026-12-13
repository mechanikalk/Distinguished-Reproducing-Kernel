import NativeContactSolution

/-! Carry the one-contact reconstruction at each supported level. -/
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





structure OneReport (Q : X → X → Prop) (e f i : X) : Prop where
  prior : FactorsReport Q e f i
  cut : ∀ (P : X → X → Prop) a b o A r s, FactorGeometry P a b o → RowGraph P a b o A →
    P r s → CutArithmetic A r s P a b o
  single : ∀ (P : X → X → Prop) a b o A, FactorGeometry P a b o → RowGraph P a b o A →
    (SingleMissing A ↔ OneArithmetic A P a b o)
  live : ∀ K : X → X → X → Prop, LiveReading K ∧ Agree K (Regrow K) ↔
    ∃ a b o, OneState K a b o
  reading : ∀ A : X → X → X → Prop, LiveReading A → MeasureReturn A →
    ∃ a b o, OneState (MeasureRead A LiftTable) a b o ∧ OneArithmetic A (Flow.Contact A) a b o
  recover : Sweep Q e → ∀ K o, Origin Q o → Agree K (Dual Q e true) → OneState K e f o

theorem one_report (h : Three Q e f i) : OneReport Q e f i :=
  let r := factors_report h
  ⟨r,fun _ _ _ _ _ _ _ => cut_arithmetic,fun _ _ _ _ _ => one_decoder,
    fun _ => one_live,fun _ => one_solution,fun s K o p k => one_state.mpr (r.recover s K o p k)⟩

#print axioms OneReport
#print axioms one_report
end Concise.NativeIncidenceDiagram.LocalBook.Profile
