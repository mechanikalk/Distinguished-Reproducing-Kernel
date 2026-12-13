import NativePolarTransportProject
import NativePolarTransportEvaluate

/-! Incidence determines the adjoint uniquely, and transposing twice returns the original point without a mirror assumption. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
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

omit p in
theorem Adjoint.radial (h : Adjoint Q e f x u) : Radial Q e x := by
  obtain ⟨_,g,_⟩ := h.2
  exact g.2.1

theorem Adjoint.at_unit (h : Adjoint Q e f x u) (m : Times Q e f t x v) :
    Q u t ↔ Q e v :=
  (adjoint_evaluate p h (p.unit_left h.1) m).symm

theorem adjoint_iff (rx : Radial Q e x) (ru : Radial Q e u) :
    Adjoint Q e f x u ↔ ∀ t v, Times Q e f t x v → (Q u t ↔ Q e v) := by
  refine ⟨fun h _ _ m => h.at_unit p m,?_⟩
  intro g
  obtain ⟨w,h⟩ := adjoint_exists p rx
  have eq : w=u := by
    apply p.axis_unique h.1 ru
    intro t rt
    obtain ⟨v,m⟩ := p.product rt rx
    exact (h.at_unit p m).trans (g t v m).symm
  exact eq ▸ h

theorem adjoint_unit : Adjoint Q e f e e := by
  obtain ⟨k,ck⟩ := p.corner
  exact ⟨.inl rfl,k,⟨.inl rfl,.inl rfl,ck.1,k,k,ck,.inl rfl,ck.1,ident⟩,(p.diagonal ck).2.1⟩

theorem adjoint_zero : Adjoint Q e f o o :=
  ⟨zero_axis p.origin,e,p.row_zero (.inl rfl),p.high⟩

theorem Adjoint.reverse (h : Adjoint Q e f x u) : Adjoint Q e f u x := by
  apply (adjoint_iff p h.1 h.radial).mpr
  intro t v m
  have g := adjoint_evaluate p h m (p.unit_left h.radial)
  exact ⟨fun k => p.symmetric (g.mp (p.symmetric k)),fun k => p.symmetric (g.mpr (p.symmetric k))⟩

theorem Adjoint.live (h : Adjoint Q e f x u) (nx : ¬ Origin Q x) : ¬ Origin Q u := by
  intro ho
  have r := h.reverse p
  rw [p.pin ho] at r
  exact nx ((adjoint_unique p r (adjoint_zero p)).symm ▸ p.origin)

theorem Adjoint.product (hx : Adjoint Q e f x u) (hy : Adjoint Q e f y v)
    (xy : Times Q e f x y z) (vu : Times Q e f v u w) : Adjoint Q e f z w := by
  apply (adjoint_iff p (product_axis xy) (product_axis vu)).mpr
  intro t c m
  obtain ⟨_,tx⟩ := p.product (product_axes m).1 hx.radial
  exact (adjoint_evaluate p hx vu tx).symm.trans (hy.at_unit p (p.associate tx xy m))

#print axioms Adjoint.radial
#print axioms Adjoint.at_unit
#print axioms adjoint_iff
#print axioms adjoint_unit
#print axioms adjoint_zero
#print axioms Adjoint.reverse
#print axioms Adjoint.live
#print axioms Adjoint.product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
