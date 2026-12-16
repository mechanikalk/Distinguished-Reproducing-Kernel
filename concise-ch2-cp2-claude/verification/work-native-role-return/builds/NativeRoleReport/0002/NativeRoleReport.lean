import NativeRoleObligations

/-! The recovery statements at an accepted proof level, including the dependence of selection on full labels. -/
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


structure RoleReport (Q : X → X → Prop) (e f i : X) : Prop where
  prior : WholeReport Q e f i
  relation : ∀ (K : X → X → X → Prop) a b o, State.Founded K a b o ↔ Datum K a b o
  empty : ∀ (K : X → X → X → Prop) a b o, Agree K (Derives (Participation K) K a b o) → ¬ ¬ Populated K
  alternatives : ∀ (P : X → X → Prop) a b o, (∃ K, Alternative P K a b o) ↔ State.SharedEdge P a b o
  laws : ∀ (K : X → X → X → Prop) a b o, State.Founded K a b o → ProjectedLaws (Participation K) a b o K
  forced : ∀ (P : X → X → Prop) a b o, (∃ K, Alternative P K a b o) → ProjectedLaws P a b o (Necessary P a b o)
  degrees : ∀ (P : X → X → Prop) (K : X → X → X → Prop) a b o,
    DiagonalClosed P K a b o ↔ DualTests P a b o ∧
      ∃ J, Degrees P a J ∧ Agree K (PowerUnion P a b o J)
  least : ∀ (K : X → X → X → Prop) a b o, State.Founded K a b o ↔ Irredundant (Participation K) K a b o
  mandatory : ∀ (K : X → X → X → Prop) a b o, State.Founded K a b o → Agree K (Obligatory (Participation K) a b o)
  extra : ∀ (P : X → X → Prop) a b o, DualTests P a b o →
    ∃ K L, Irredundant P K a b o ∧ Alternative P L a b o ∧
      (∀ D, Transport K D ↔ Transport L D) ∧ State.Subtable K L ∧ ¬ State.Subtable L K ∧ ¬ Irredundant P L a b o
  derivation : ∀ (P : X → X → Prop) (K : X → X → X → Prop) a b o,
    DiagonalClosed P K a b o → Agree (Derives P K a b o) (Necessary P a b o)
  support : (∃ j, SupportedWhole Q e f j ∧ Sweep Q e) ↔
    (∃ o K, Alternative Q K e f o) ∧ TwinRepresentative Q e f ∧ Cover Q e ∧ Settled Q e

theorem role_of_whole (h : WholeReport Q e f i) : RoleReport Q e f i :=
  ⟨h,fun _ _ _ _ => State.founded_iff,fun _ _ _ _ => derives_nonempty,
    fun _ _ _ _ => role_source,fun _ _ _ _ => State.Founded.arithmetic,
    fun _ _ _ _ => necessary_arithmetic,fun _ _ _ _ _ => diagonal_iff_union,
    fun _ _ _ _ => founded_irredundant,fun _ _ _ _ => State.Founded.all_witnesses,
    fun _ _ _ _ => extra_alternative,fun _ _ _ _ _ => DiagonalClosed.returns,role_support_exists⟩

theorem role_report (h : Three Q e f i) : RoleReport Q e f i :=
  role_of_whole (whole_report h)

theorem role_read {n : Nat} (key : Numeral Q e f (levels Q e f i n).count x)
    (out : WithWhole Q e f i x) : RoleReport Q e f i :=
  role_of_whole (wholeBook_read key out).1

#print axioms RoleReport
#print axioms role_of_whole
#print axioms role_report
#print axioms role_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile
