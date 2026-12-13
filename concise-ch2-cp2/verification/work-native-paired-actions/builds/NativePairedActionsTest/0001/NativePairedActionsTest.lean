import NativePairedActionsProduct
import NativePairedActionsSlide

/-! Read the pairing by probing a column with all paired symmetries. The only extra case in the multiplication graph is the zero row. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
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
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def Test (K : X → X → X → Prop) (e o x y a : X) :=
  Radial (KernelEdges K) e a ∧
  ∀ t u, Move K e o t y u → (KernelEdges K x u ↔ KernelEdges K a t)

def Apply (K : X → X → X → Prop) (e o a x y : X) :=
  Radial (KernelEdges K) e x ∧ ((a=o ∧ y=o) ∨ Move K e o a x y)

variable (d : Frame K e f o)
include d

theorem Frame.apply_iff :
    Apply K e o a x y ↔ Times (KernelEdges K) e f a x y := by
  constructor
  · rintro ⟨rx,⟨rfl,rfl⟩|m⟩
    · exact d.spine.times_zero_left rx
    · exact (d.times (d.active m) rx).mp m
  · intro h
    obtain ⟨ra,rx⟩ := product_axes h
    refine ⟨rx,?_⟩
    rcases d.spine.split ra with z|n
    · obtain rfl := d.pin z
      exact .inl ⟨rfl,d.spine.incidence.rays.single h (d.spine.times_zero_left rx)⟩
    · exact .inr ((d.times ⟨ra,n⟩ rx).mpr h)

theorem Frame.test (g : Projective.pairing (KernelEdges K) e x y a) : Test K e o x y a := by
  refine ⟨g.1,?_⟩
  rintro t u ⟨_,_,h,mt,my⟩
  exact (g.2 t u (move_scale d.spine h.rows h.left mt my)).symm

theorem Frame.test_iff : Test K e o x y a ↔ Projective.pairing (KernelEdges K) e x y a := by
  refine ⟨fun h => ?_,d.test⟩
  obtain ⟨b,rb,g,_⟩ := pair_value d.spine x y
  suffices a=b from this.symm ▸ g
  apply d.spine.axis_unique h.1 rb
  intro t rt
  rcases d.spine.split rt with z|n
  · exact ⟨fun j => (z _ (d.turn j)).elim,fun j => (z _ (d.turn j)).elim⟩
  obtain ⟨_,v⟩ := d.total ⟨rt,n⟩ y
  exact (h.2 _ _ v).symm.trans ((d.test g).2 _ _ v)

#print axioms Test
#print axioms Apply
#print axioms Frame.apply_iff
#print axioms Frame.test
#print axioms Frame.test_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
