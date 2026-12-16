import NativeFactorsState

/-! Carry the contact, measurement and return laws at each supported level. -/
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




structure FactorsReport (Q : X → X → Prop) (e f i : X) : Prop where
  prior : RechartReport Q e f i
  strip : ∀ (K : X → X → X → Prop) a b o, FactorStrip K a b o →
    Spine (Touches K o) a b o ∧ Anchor (Touches K o) a
  geometry : ∀ (P : X → X → Prop) a b o, FactorGeometry P a b o →
    (∀ x y, LiftTable P a b o x y o ↔ P x y) ∧ PlaneArithmetic P a b o ∧
    (∀ x y u, RowChart P a b o x y u → ∀ w z,
      ContactLift P o x y u w z ↔ ChartVector P a o x y u w z)
  test : ∀ (P : X → X → Prop) a b o,
    FactorGeometry P a b o ∧ CommonProbe P (LiftTable P a b o) ↔ Start P a b o
  flip : ∀ (P : X → X → Prop) a b o,
    FactorGeometry P a b o ∧ Exchangeable (DrawFactor P a b o) ↔ Start P a b o
  stable : ∀ K : X → X → X → Prop, Agree (Stabilized K) (Regrow (Stabilized K))
  live : ∀ K : X → X → X → Prop, LiveReading K ∧ Agree K (Regrow K) ↔
    ∃ a b o, FactorsState K a b o
  second : ∀ K : X → X → X → Prop, LiveReading (Stabilized K) →
    ∃ a b o, FactorsState (Regrow K) a b o
  readings : ∀ A : X → X → X → Prop, LiveReading A ∧ MeasureReturn A ↔
    ∃ a b o, MeasuredArithmetic (Flow.Contact A) a b o (MeasureRead A LiftTable) A
  unique : ∀ A K L : X → X → X → Prop, State.Measures A K → State.Measures A L → Agree K L
  recover : Sweep Q e → ∀ K o, Origin Q o → Agree K (Dual Q e true) → FactorsState K e f o

theorem factors_report (h : Three Q e f i) : FactorsReport Q e f i :=
  let r := rechart_report h
  ⟨r,fun _ _ _ _ t => ⟨t.spine,t.anchor⟩,
    fun _ _ _ _ t => ⟨t.contact,t.arithmetic,fun _ _ _ => lift_vector t.spine t.anchor⟩,
    fun _ _ _ _ => geometry_test,fun _ _ _ _ => geometry_flip,regrow_stable,
    fun _ => factors_live,fun _ => factors_second,fun _ => measured_bootstrap,
    fun _ _ _ => measure_unique,fun s K o p k => factors_full.mpr (r.recover s K o p k)⟩

#print axioms FactorsReport
#print axioms factors_report
end Concise.NativeIncidenceDiagram.LocalBook.Profile
