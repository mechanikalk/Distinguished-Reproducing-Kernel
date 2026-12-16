import NativeAntipodeState

/-! Carry the antipodal reconstruction at each supported level. -/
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





structure AntipodeReport (Q : X → X → Prop) (e f i : X) : Prop where
  prior : OneReport Q e f i
  recoverGraph : ∀ (P : X → X → Prop) a b o A, FactorGeometry P a b o → RowGraph P a b o A →
    AntipodeArithmetic A P a b o ∧ Agree (TableReturn A) A
  uniqueness : ∀ (P : X → X → Prop) a b o A, FactorGeometry P a b o → RowGraph P a b o A →
    ∀ (R : X → X → Prop) c d j, FactorGeometry R c d j → RowGraph R c d j A →
      Equivalent P R ∧ a=c ∧ o=j
  criterion : ∀ (P : X → X → Prop) a b o A, FactorGeometry P a b o → RowGraph P a b o A →
    (SingleMissing A ↔ SymmetricLabels A) ∧ (SingleMissing A ↔ NormsCentral P a b) ∧
    (SingleMissing A ↔ NormsCommute P a b)
  live : ∀ K : X → X → X → Prop, LiveReading K ∧ Agree K (Regrow K) ↔
    ∃ a b o, AntipodeState K a b o
  reading : ∀ A : X → X → X → Prop, LiveReading A → MeasureReturn A →
    ∃ a b o, AntipodeState (MeasureRead A LiftTable) a b o ∧ AntipodeArithmetic A (Flow.Contact A) a b o ∧ Agree (TableReturn A) A
  recover : Sweep Q e → ∀ K o, Origin Q o → Agree K (Dual Q e true) → AntipodeState K e f o

theorem antipode_report (h : Three Q e f i) : AntipodeReport Q e f i :=
  let r := one_report h
  ⟨r,fun _ _ _ _ _ g v => ⟨antipode_decoder g v,projection_return g v⟩,
    fun _ _ _ _ _ g v _ _ _ _ => geometry_unique g v,
    fun _ _ _ _ _ g v => ⟨missing_symmetric g v,missing_central g v,missing_commute g v⟩,
    fun _ => antipode_live,fun _ => antipode_solution,fun s K o p k => antipode_state.mpr (r.recover s K o p k)⟩

#print axioms AntipodeReport
#print axioms antipode_report
end Concise.NativeIncidenceDiagram.LocalBook.Profile
