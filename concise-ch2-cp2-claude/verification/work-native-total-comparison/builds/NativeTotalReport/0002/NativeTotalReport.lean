import NativeTotalSupport

/-! The recovery statements at an accepted proof level, including the two actions and recovery from one trial. -/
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





structure TotalReport (Q : X → X → Prop) (e f i : X) : Prop where
  prior : SightReport Q e f i
  single : ∀ (K : X → X → X → Prop) a b c, ReturnsAt K a b c ↔ Datum K a b c
  reflection : ∀ K : X → X → X → Prop, WholeComparison K ↔ Reflects K
  all : ∀ K : X → X → X → Prop, WholeComparison K ↔ ∃ a b c, ReturnsAt K a b c
  marks : ∀ (K : X → X → X → Prop) e f o a b c, ReturnsAt K e f o →
    Trial K a b c → Productive K a b c → c=o ∧ a=e ∧ ReturnsAt K a b c
  orbit : ∀ (K : X → X → X → Prop) e f o x y, ReturnsAt K e f o → ¬ Origin (Links K) x →
    (Aligned (Links K) x y ↔ y=o ∨ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Partner K x y)
  inverse : ∀ (K : X → X → X → Prop) e f o, ReturnsAt K e f o → ∀ x,
    ((∃ y, SymmetryInverse K e x y) ↔ Radial (Links K) e x ∧ x≠o)
  reciprocal : ∀ (K : X → X → X → Prop) e f o x, ReturnsAt K e f o →
    Radial (Links K) e x → ¬ Origin (Links K) x →
      ∃ y, Radial (Links K) e y ∧ ¬ Origin (Links K) y ∧
      SymmetryInverse K e x y ∧ SymmetryInverse K e y x ∧
      ∀ z, SymmetryInverse K e x z ∨ SymmetryInverse K e z x → z=y
  arithmetic : ∀ K : X → X → X → Prop, WholeComparison K → OrbitOutput K
  fold : ∀ K L : X → X → X → Prop, WholeComparison K → FullReply K L →
    WholeComparison L ∧ (∃ T, FullReply L T) ∧ ∀ T, FullReply L T → Agree K T
  recovered : ∀ (K L : X → X → X → Prop) e f o, ReturnsAt K e f o → FullReply K L → OrbitOutput L
  same : ∀ K L T : X → X → X → Prop, WholeComparison K → WholeComparison L →
    OrbitMeasure K T → OrbitMeasure L T → Agree K L
  remaining : ∀ (P : X → X → Prop) a b c, TotalSupport P a b c ↔ SupportsGeometry P a b c

theorem total_of_sight (h : SightReport Q e f i) : TotalReport Q e f i :=
  ⟨h,fun _ _ _ _ => returns_at_iff,fun _ => comparison_iff,fun _ => comparison_one,
    fun _ _ _ _ _ _ _ => single_forces_all,fun _ _ _ _ _ _ m => total_orbit m.datum,
    fun _ _ _ _ m => total_inverse_domain m.datum,fun _ _ _ _ _ m => total_inverse_value m.datum,
    fun _ => WholeComparison.arithmetic,fun _ _ => WholeComparison.fold,
    fun _ _ _ _ _ => ReturnsAt.recovered,fun _ _ _ m n => orbit_table_unique m n,
    fun _ _ _ _ => total_support_iff⟩

theorem total_report (h : Three Q e f i) : TotalReport Q e f i :=
  total_of_sight (sight_report h)

theorem total_read {n : Nat} (key : Numeral Q e f (levels Q e f i n).count x)
    (out : WithSight Q e f i x) : TotalReport Q e f i :=
  total_of_sight (sightBook_read key out).1

#print axioms TotalReport
#print axioms total_of_sight
#print axioms total_report
#print axioms total_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile
