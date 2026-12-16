import NativePencilSolution

/-! The recovery statements at an accepted proof level, including point drawings from either complete measurement. -/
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
variable {K L : X → X → X → Prop}



structure PencilReport (Q : X → X → Prop) (e f i : X) : Prop where
  prior : RoleReport Q e f i
  datum : ∀ (K : X → X → X → Prop) a b o, PencilFixed K a b o ↔ Datum K a b o
  geometry : ∀ (K : X → X → X → Prop) a b o, PencilFixed K a b o →
    PencilOutput (Participation K) K a b o
  compulsory : ∀ (K : X → X → X → Prop) a b o, PencilFixed K a b o →
    Agree K (PencilCore (Participation K) a b o)
  intersection : ∀ (P : X → X → Prop) a b o, (∃ K, PencilCandidate P K a b o) →
    PencilOutput P (PencilCore P a b o) a b o
  same : ∀ (K M L : X → X → X → Prop) e f o a i j,
    PencilFixed K e f o → PencilFixed M a i j →
    PencilMeasure (Participation K) e f o L → PencilMeasure (Participation M) a i j L → Agree K M
  meaning : ∀ (K : X → X → X → Prop) a b o, PencilFixed K a b o →
    let P := Participation K
    Agree (Returned P a b o) (Projective.spread P a true) ∧
    Agree (PencilResidual P a b o) (Projective.quadrance P a true) ∧
    ∀ L, PencilMeasure P a b o L → MatchesDrawings P a b o L

theorem pencil_of_role (h : RoleReport Q e f i) : PencilReport Q e f i :=
  ⟨h,fun _ _ _ _ => pencil_datum,fun _ _ _ _ => PencilFixed.arithmetic,
    fun _ _ _ _ => PencilFixed.core,fun _ _ _ _ => pencil_core_output,
    fun _ _ _ _ _ _ _ _ _ => common_measure,fun _ _ _ _ => pencil_only⟩

theorem pencil_report (h : Three Q e f i) : PencilReport Q e f i :=
  pencil_of_role (role_report h)

theorem pencil_read {n : Nat} (key : Numeral Q e f (levels Q e f i n).count x)
    (out : WithRole Q e f i x) : PencilReport Q e f i :=
  pencil_of_role (roleBook_read key out).1

#print axioms PencilReport
#print axioms pencil_of_role
#print axioms pencil_report
#print axioms pencil_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile
