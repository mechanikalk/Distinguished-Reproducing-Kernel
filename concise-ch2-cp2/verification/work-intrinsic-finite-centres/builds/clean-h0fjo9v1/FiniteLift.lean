import FiniteRule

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
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace RealAxis
open ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

variable {π : Y → X} {ae : Y}
variable (lft : Polar.Lift Q e π) (sp : Spine Q e f o) (ea : π ae=e)
include lft sp ea

/- The added point is on the axis, where the lift has singleton fibres. -/
theorem lift_through_iff {V : Y → Y → Prop} (uv : ∀ n x, V n x ↔ U (π n) (π x))
    (pr : Printed Q e e U) (j z : Y) :
    Through (Pull Q π) ae V j z ↔ Through Q e U (π j) (π z) := by
  have rad := lft.axis_iff ea z
  have test (rz : Radial Q e (π z)) :
      RealAxis.Compatible (Pull Q π) ae
        (fun k x => V k x ∨ (x=z ∧ Later (Pull Q π) ae k j)) ↔
      RealAxis.Compatible Q e (fun k x => U k x ∨ (x=π z ∧ Later Q e k (π j))) := by
    apply lift_compatible_iff lft sp ea
    · intro k x
      exact or_congr (uv k x) (and_congr
        ⟨congrArg π,fun h => (lft.single rz h.symm).symm⟩ (lift_later_iff lft sp ea k j))
    rintro n x _ (u|⟨rfl,_⟩)
    · exact printed_radial sp (.inl rfl) pr u
    exact rz
  exact ⟨fun ⟨r,a⟩ => ⟨rad.mp r,(test (rad.mp r)).mp a⟩,
    fun ⟨r,a⟩ => ⟨rad.mpr r,(test r).mpr a⟩⟩

theorem lift_finite_iff : FiniteCentres (Pull Q π) ae ↔ FiniteCentres Q e := by
  have ri : Radial Q e (π ae) := .inl ea.symm
  have mark := lift_mark_iff lft sp ea
  have rule {U : X → X → Prop} {V : Y → Y → Prop}
      (uv : ∀ n x, V n x ↔ U (π n) (π x)) (pr : Printed Q e e U) :
      ((∀ j, Mark (Pull Q π) ae j → ∃ z, Through (Pull Q π) ae V j z) →
        ∃ z, ∀ j, Mark (Pull Q π) ae j → Through (Pull Q π) ae V j z) ↔
      ((∀ j, Mark Q e j → ∃ z, Through Q e U j z) →
        ∃ z, ∀ j, Mark Q e j → Through Q e U j z) := by
    have step := lift_through_iff lft sp ea uv pr
    exact imp_congr (lft.every fun j => imp_congr (mark j) (lft.witness (step j)))
      (lft.witness fun z => lft.every fun j => imp_congr (mark j) (step j z))
  constructor
  · intro test U pr
    have base : Printed Q e (π ae) U := by rw [ea]; exact pr
    have uv : ∀ n x, Pull U π n x ↔ U (π n) (π x) := fun _ _ => Iff.rfl
    exact (rule uv pr).mp (test _ (lift_printed lft sp ea ri base))
  intro test V pv
  obtain ⟨U,base,uv⟩ := descend_printed lft sp ea ri pv
  rw [ea] at base
  exact (rule uv base).mpr (test _ base)

#print axioms lift_through_iff
#print axioms lift_finite_iff
end RealAxis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
