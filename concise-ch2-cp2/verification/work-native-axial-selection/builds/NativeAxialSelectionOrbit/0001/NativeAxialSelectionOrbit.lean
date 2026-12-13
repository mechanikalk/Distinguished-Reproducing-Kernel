import NativeIntrinsicTestDual

/-! A two-valued orbit under inner conjugation must be a singleton. Comparing scalings by b and b + 1 avoids counting and any assumption on characteristic. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

theorem orbit_collapse (p : Spine Q e f o) (ry : Radial Q e y)
    (alt : ∀ {b z}, ¬ Origin Q b → Times Q e f b x z →
      Times Q e f x b z ∨ Times Q e f y b z)
    (bx : Times Q e f b x z) : Times Q e f x b z := by
  have ops := Seed.moves p.incidence p.moves
  have step {c u} (cu : Times Q e f c x u) : Times Q e f x c u ∨ Times Q e f y c u := by
    obtain ⟨rc,rx⟩ := product_axes cu
    rcases p.split rc with hz|nz
    · obtain rfl := p.pin hz
      exact .inl (p.incidence.rays.single (p.times_zero_left rx) cu ▸ p.times_zero_right rx)
    exact alt nz cu
  obtain ⟨rb,rx⟩ := product_axes bx
  rcases step bx with same|yb
  · exact same
  obtain ⟨c,inc⟩ := ops.sum_exists p.origin rb (show Radial Q e e from .inl rfl)
  obtain ⟨_,cx⟩ := p.product inc.1 rx
  have sum := p.right_dist inc bx (p.unit_left rx) cx
  rcases step cx with xc|yc
  · obtain ⟨_,xb⟩ := p.product rx rb
    have eq := ops.cancel p.origin (ops.commute p.origin sum)
      (ops.commute p.origin (p.left_dist inc xb (p.unit_right rx) xc))
    exact eq.symm ▸ xb
  exact (ops.cancel p.origin sum (p.left_dist inc yb (p.unit_right ry) yc)).symm ▸ yb

#print axioms orbit_collapse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
