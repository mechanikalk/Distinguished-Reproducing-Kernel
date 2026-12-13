import NativePolarReturnIdentify

/-! A single comparison-preserving correspondence gives commutativity for both signs. A self-loop at the pivot distinguishes the other normalization. -/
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

variable (p : Spine Q e f o)
include p

theorem PolarReturn.classify (h : PolarReturn Q e o D) :
    (ContactUnit Q e ∧ MirrorsAxis Q e f D) ∨
    (Q e e ∧ MirrorsAxis Q e f (Chain D (fun x y => IntrinsicSum Q x y o))) := by
  obtain ⟨_,d⟩ := h.1.left e
  rcases h.choice p d with ⟨_,c⟩|⟨_,c⟩
  · exact .inl ⟨c,h.adjoint p c⟩
  exact .inr ⟨c,h.flipped p c⟩

theorem PolarReturn.commute (h : PolarReturn Q e o D) : Commute Q := by
  rcases h.classify p with ⟨_,a⟩|⟨_,a⟩
  · exact mirror_comm p h.1 a
  exact mirror_comm p (compose_bridge h.1 (negate_bridge p)) a

theorem return_branches : ReflectsTable Q e o ↔ Commute Q ∧ (ContactUnit Q e ∨ Q e e) := by
  refine ⟨?_,fun h => construct_return p h.1 h.2⟩
  rintro ⟨_,d⟩
  exact ⟨d.commute p,(d.classify p).imp And.left And.left⟩

theorem PolarReturn.start (h : PolarReturn Q e o D) (n : ¬ Q e e) : Start Q e f o :=
  ⟨weak_sketch_iff.mpr p,h.commute p,((return_branches p).mp ⟨_,h⟩).2.resolve_right n⟩

theorem polar_return_iff : (ReflectsTable Q e o ∧ ¬ Q e e) ↔ Start Q e f o := by
  refine ⟨fun ⟨⟨_,h⟩,n⟩ => h.start p n,fun s => ?_⟩
  exact ⟨construct_return p s.2.1 (.inl s.2.2),contact_clean p s.2.2 e⟩

theorem polar_fixed_iff :
    (∃ D, PolarReturn Q e o D ∧ D e e) ↔ Start Q e f o := by
  constructor
  · rintro ⟨_,h,fix⟩
    exact h.start p ((h.sign p fix).1.mp rfl)
  intro s
  obtain ⟨⟨_,h⟩,n⟩ := (polar_return_iff p).mpr s
  obtain ⟨_,d⟩ := h.1.left e
  exact ⟨_,h,(h.sign p d).1.mpr n ▸ d⟩

#print axioms PolarReturn.classify
#print axioms PolarReturn.commute
#print axioms return_branches
#print axioms PolarReturn.start
#print axioms polar_return_iff
#print axioms polar_fixed_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
