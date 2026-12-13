import NativeTableResponseLine
import NativeTableResponseProbes
import NativeTableResponseReturn

/-! Evaluate the motion rule on the axis by matching the probes of the second argument. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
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
variable (p : Spine Q e f o)
include p

theorem probe_adjoint (adj : Adjoint Q e f y k) : SameProbes Q e y k e :=
  (probe_equal p (line_pair p (.inl rfl) adj (p.unit_left adj.1)) (probe_unit p adj.1)).mpr rfl

theorem at_line (rule : LineRule Q e K) (adj : Adjoint Q e f y k)
    (xk : Times Q e f x k a) (kx : Times Q e f k x b)
    (ea : Plus Q e f e a h) (eb : Plus Q e f e b t)
    (ht : Times Q e f h t l) (lh : Times Q e f l h w) : K x y z ↔ z=w := by
  obtain ⟨U,u,ux⟩ := p.moves.dilations x (product_axes xk).1
  obtain ⟨V,v,vk⟩ := p.moves.dilations k adj.1
  exact (rule U V x y k u v ux vk adj.radial (probe_adjoint p adj) z).trans
    (return_iff p u v ux vk xk kx ea eb ht lh)

theorem at_unit (rule : LineRule Q e K) (rx : Radial Q e x)
    (ex : Plus Q e f e x h) (hh : Times Q e f h h t) (th : Times Q e f t h w) :
    K x e z ↔ z=w :=
  at_line p rule (adjoint_unit p) (p.unit_right rx) (p.unit_left rx) ex ex hh th

#print axioms probe_adjoint
#print axioms at_line
#print axioms at_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
