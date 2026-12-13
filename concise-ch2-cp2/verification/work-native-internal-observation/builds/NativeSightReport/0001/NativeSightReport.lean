import NativeSightSupport

/-! The recovery statements at an accepted proof level, including fold-back and arithmetic without input marks. -/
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




structure SightReport (Q : X → X → Prop) (e f i : X) : Prop where
  prior : PencilReport Q e f i
  comparison : ∀ K : X → X → X → Prop, Reflects K ↔ ∃ a b c, Datum K a b c
  live : ∀ K : X → X → X → Prop, Reflects K → Populated K
  all : ∀ K : X → X → X → Prop, Reflects K ↔
    ∀ P : (X → X → X → Prop) → Prop, (∀ A B, Agree A B → P A → P B) →
      (P K ↔ ∀ L, Reply K L → P L)
  cells : ∀ (K : X → X → X → Prop), Reflects K → ∀ x y z,
    (K x y z ↔ ∀ L, Reply K L → L x y z) ∧ (K x y z ↔ ∃ L, Reply K L ∧ L x y z)
  fold : ∀ K L : X → X → X → Prop, Reflects K → Reply K L →
    Reflects L ∧ (∃ T, Reply L T) ∧ ∀ T, Reply L T → Agree K T
  arithmetic : ∀ K : X → X → X → Prop, Reflects K → UnmarkedOutput K
  recovered : ∀ K L : X → X → X → Prop, Reflects K → Reply K L → UnmarkedOutput L
  same : ∀ K L T : X → X → X → Prop, Reflects K → Reflects L →
    WholeMeasure K T → WholeMeasure L T → Agree K L
  remaining : ∀ (P : X → X → Prop) a b o, SupportsGeometry P a b o ↔
    (∃ K, PencilCandidate P K a b o) ∧ TwinRepresentative P a b ∧
    Continuity.Cover P a ∧ Continuity.Settled P a

theorem sight_of_pencil (h : PencilReport Q e f i) : SightReport Q e f i :=
  ⟨h,fun _ => reflects_iff,fun _ => Reflects.live,fun _ => reflects_propositions,
    fun _ => Reflects.cells,fun _ _ => Reflects.fold,fun _ => Reflects.arithmetic,
    fun _ _ => Reflects.recovered,fun _ _ _ a b => whole_unique a b,
    fun _ _ _ _ => sight_geometry_iff⟩

theorem sight_report (h : Three Q e f i) : SightReport Q e f i :=
  sight_of_pencil (pencil_report h)

theorem sight_read {n : Nat} (key : Numeral Q e f (levels Q e f i n).count x)
    (out : WithPencil Q e f i x) : SightReport Q e f i :=
  sight_of_pencil (pencilBook_read key out).1

#print axioms SightReport
#print axioms sight_of_pencil
#print axioms sight_report
#print axioms sight_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile
