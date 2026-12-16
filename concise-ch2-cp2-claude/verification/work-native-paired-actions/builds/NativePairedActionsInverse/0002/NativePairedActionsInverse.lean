import NativePairedActionsBase
import NativePairedActionsPair

/-! The two axis images of a simultaneous reindexing are reciprocal after applying the projective adjoint to the second. No commutative multiplication is needed. -/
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
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

theorem Action.inverse (p : Spine (KernelEdges K) e f o) (anc : Anchor (KernelEdges K) e)
    (h : Action K o M N) (ma : M e a) (nb : N e b)
    (adj : Adjoint (KernelEdges K) e f b k) : Times (KernelEdges K) e f a k e := by
  have m := Seed.moves p.incidence p.moves
  have ra := p.parallel_axis h.rows h.left (.inl rfl) ma
  obtain ⟨_,ak⟩ := p.product ra adj.1
  obtain ⟨_,v,hz,rv,g,hit⟩ := id anc
  obtain rfl := p.pin hz
  obtain ⟨_,mv⟩ := h.rows.total v
  have av := p.parallel_product h.rows h.left ma rv mv
  obtain ⟨_,rk⟩ := p.product (product_axis av) adj.1
  have j := pair_move p h.rows h.cols h.left h.right ma nb adj mv nb (p.unit_pair rv) av rk
  have he := (pair_hit p j).mp ((h.edge mv nb).mp hit)
  obtain ⟨_,ho,ss⟩ := (anchor_edge p.incidence p.moves anc (product_axis rk)).mp he
  obtain rfl := p.pin ho
  have ve := (p.incidence.projective_plus p.moves _ _ _).mp ⟨rv,.inl rfl,zero_axis p.origin,g⟩
  have av_a := p.left_dist ve av (p.unit_right ra) (p.times_zero_right ra)
  have s := p.right_dist av_a rk ak (p.times_zero_left adj.1)
  exact (m.cancel p.origin s (m.commute p.origin ss)) ▸ ak

#print axioms Action.inverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
