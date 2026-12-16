import ContactLiftPrint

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

/- Each finite witness can be lifted separately. The equality branch of
   Ball uses injectivity only above the marked ray. -/
variable {π : Y → X} {ae : Y}
variable (lft : Polar.Lift Q e π) (sp : Spine Q e f o) (ea : π ae=e)
include lft sp ea

theorem lift_positive_iff (t : Y) : Flow.Positive (Pull Q π) ae t ↔ Flow.Positive Q e (π t) := by
  obtain ⟨_,fb⟩ := lft.onto f
  obtain ⟨_,oc⟩ := lft.onto o
  have live (d : Y) := and_congr (lift_mark_iff lft sp ea d) (not_congr (lft.origin d))
  exact lft.witness fun d => lft.witness fun a =>
    and_congr (live d) (and_congr (live a) (lft.projective_times sp ea fb oc))

theorem lift_later_iff (j k : Y) :
    Flow.Later (Pull Q π) ae j k ↔ Flow.Later Q e (π j) (π k) := by
  obtain ⟨_,fb⟩ := lft.onto f
  obtain ⟨_,oc⟩ := lft.onto o
  exact lft.witness fun a => and_congr (lift_mark_iff lft sp ea a) (lft.projective_plus sp ea fb oc)

theorem lift_square_iff (x a : Y) :
    Flow.SquareNorm (Pull Q π) ae x a ↔ Flow.SquareNorm Q e (π x) (π a) := by
  obtain ⟨_,fb⟩ := lft.onto f
  obtain ⟨_,oc⟩ := lft.onto o
  exact lft.witness fun _ => and_congr (lft.projective_star sp ea fb oc)
    (lft.projective_times sp ea fb oc)

theorem lift_ball_iff (x y t : Y) (rx : Radial Q e (π x)) :
    Flow.Ball (Pull Q π) ae x y t ↔ Flow.Ball Q e (π x) (π y) (π t) := by
  obtain ⟨_,fb⟩ := lft.onto f
  obtain ⟨_,oc⟩ := lft.onto o
  refine or_congr ⟨congrArg π,lft.single rx⟩ (lft.witness fun d => lft.witness fun a =>
    lft.witness fun w => lft.witness fun b => ?_)
  exact and_congr (lft.projective_plus sp ea fb oc) (and_congr (lift_square_iff lft sp ea d a)
    (and_congr (lift_square_iff lft sp ea w b) (lft.projective_plus sp ea fb oc)))

theorem lift_near_iff (x y k : Y) :
    Flow.Near (Pull Q π) ae x y k ↔ Flow.Near Q e (π x) (π y) (π k) := by
  obtain ⟨_,fb⟩ := lft.onto f
  obtain ⟨_,oc⟩ := lft.onto o
  refine lft.witness fun d => lft.witness fun a => lft.witness fun _ => lft.witness fun r => ?_
  exact and_congr (lft.projective_plus sp ea fb oc) (and_congr (lift_square_iff lft sp ea d a)
    (and_congr (lft.projective_times sp ea fb oc) (and_congr (lift_positive_iff lft sp ea r)
      ((lft.projective_plus sp ea fb oc).trans (by rw [ea])))))

theorem lift_fast_iff {V : Y → Y → Prop} (uv : ∀ n x, V n x ↔ U (π n) (π x)) :
    Flow.FastGraph (Pull Q π) ae V ↔ Flow.FastGraph Q e U := by
  obtain ⟨_,fb⟩ := lft.onto f
  obtain ⟨_,oc⟩ := lft.onto o
  have mark := lift_mark_iff lft sp ea
  have late := lift_later_iff lft sp ea
  refine lft.every fun j => lft.every fun r => lft.every fun s =>
    imp_congr (mark j) (imp_congr (mark r) (imp_congr (mark s)
      (imp_congr (late j r) (imp_congr (late j s) ?_))))
  exact lft.every fun x => lft.every fun y =>
    imp_congr (uv r x) (imp_congr (uv s y) (lft.every fun k =>
      imp_congr ((lft.projective_plus sp ea fb oc).trans (by rw [ea]))
        (lift_near_iff lft sp ea x y k)))

#print axioms lift_positive_iff
#print axioms lift_later_iff
#print axioms lift_square_iff
#print axioms lift_ball_iff
#print axioms lift_near_iff
#print axioms lift_fast_iff
end ContactsTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
