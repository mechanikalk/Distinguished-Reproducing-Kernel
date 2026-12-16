import ContactUnit
import ContactLiftFast

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {d g k s : X}

namespace ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

theorem printed_radial (sp : Spine Q e f o) (ri : Radial Q e i)
    (pr : Flow.Printed Q e i U) {n x : X} (v : U n x) : Radial Q e x := by
  obtain ⟨_,_,_,read,run⟩ := pr
  obtain ⟨y,_,val⟩ := (run n x).mp v
  generalize read y = c at val
  cases c with
  | zero => exact (sp.pin val).symm ▸ zero_axis sp.origin
  | unit => exact .inl (show x=e from val).symm
  | imag => exact (show x=i from val).symm ▸ ri
  | shift a b =>
    obtain ⟨_,_,_,_,_,_,sum⟩ := val
    exact sum.2.2.1

/- A cluster at a given representative transfers with its projected
   centre. Only the sample has to lie on the marked ray. -/
def CofinalAt (Q : X → X → Prop) (e : X) (U : X → X → Prop) (a : X) :=
  ∀ t, Flow.Positive Q e t → ∀ n, Mark Q e n →
    ∃ k x, Mark Q e k ∧ Flow.Later Q e n k ∧ U k x ∧ Flow.Ball Q e x a t

variable {π : Y → X} {ae : Y}
variable (lft : Polar.Lift Q e π) (sp : Spine Q e f o) (ea : π ae=e)
include lft sp ea

theorem lift_cofinal_iff {V : Y → Y → Prop} (uv : ∀ n x, V n x ↔ U (π n) (π x))
    (axis : ∀ n x, U n x → Radial Q e x) (a : Y) :
    CofinalAt (Pull Q π) ae V a ↔ CofinalAt Q e U (π a) := by
  have mark := lift_mark_iff lft sp ea
  refine lft.every fun t => imp_congr (lift_positive_iff lft sp ea t)
    (lft.every fun n => imp_congr (mark n) (lft.witness fun k => lft.witness fun x =>
      and_congr (mark k) (and_congr (lift_later_iff lft sp ea n k) ?_)))
  constructor
  · rintro ⟨v,ball⟩
    have u := (uv k x).mp v
    exact ⟨u,(lift_ball_iff lft sp ea x a t (axis _ _ u)).mp ball⟩
  rintro ⟨u,ball⟩
  exact ⟨(uv k x).mpr u,(lift_ball_iff lft sp ea x a t (axis _ _ u)).mpr ball⟩

theorem lift_recurrence_iff {V : Y → Y → Prop} (uv : ∀ n x, V n x ↔ U (π n) (π x))
    (pr : Flow.Printed Q e e U) :
    (∃ a, CofinalAt (Pull Q π) ae V a) ↔ ∃ a, CofinalAt Q e U a :=
  lft.witness (lift_cofinal_iff lft sp ea uv (fun _ _ => printed_radial sp (.inl rfl) pr))

/- The recurrence test quantifies over programs. In one direction pull
   the program back, and in the other descend its complete printed graph. -/
theorem lift_unit_iff : UnitStreams (Pull Q π) ae ↔ UnitStreams Q e := by
  have ri : Radial Q e (π ae) := .inl ea.symm
  constructor
  · intro test U pr fast
    have base : Flow.Printed Q e (π ae) U := by rw [ea]; exact pr
    have lifted := lift_printed lft sp ea ri base
    have uv : ∀ n x, Pull U π n x ↔ U (π n) (π x) := fun _ _ => Iff.rfl
    exact (lift_recurrence_iff lft sp ea uv pr).mp
      (test _ lifted ((lift_fast_iff lft sp ea uv).mpr fast))
  intro test V pr fast
  obtain ⟨U,base,uv⟩ := descend_printed lft sp ea ri pr
  rw [ea] at base
  exact (lift_recurrence_iff lft sp ea uv base).mpr
    (test _ base ((lift_fast_iff lft sp ea uv).mp fast))

#print axioms printed_radial
#print axioms CofinalAt
#print axioms lift_cofinal_iff
#print axioms lift_recurrence_iff
#print axioms lift_unit_iff
end ContactsTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
