import NativePolarTransportReciprocal
import NativePolarTransportLift

/-! An ordered pair of corresponding points carries its own transpose. Projection only needs uniqueness on the first axis. -/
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

def Twin (Q : X → X → Prop) (e f x y : X) :=
  ∃ a b c d, Grid Q e f a b x ∧ Grid Q e f c d y ∧ Adjoint Q e f a c ∧ Adjoint Q e f b d

structure Flag (Q : X → X → Prop) (e f : X) where
  point : X
  partner : X
  matchPoint : Twin Q e f point partner

#print axioms Twin
#print axioms Flag

theorem Twin.reverse (h : Twin Q e f x y) : Twin Q e f y x := by
  obtain ⟨_,_,_,_,g,l,r,s⟩ := h
  exact ⟨_,_,_,_,l,g,r.reverse p,s.reverse p⟩

theorem twin_total (x : X) : ∃ y, Twin Q e f x y := by
  obtain ⟨_,_,g⟩ := p.cover x
  obtain ⟨_,h⟩ := adjoint_exists p g.1
  obtain ⟨_,k⟩ := adjoint_exists p g.2.1
  obtain ⟨_,l⟩ := p.incidence.make p.moves h.1 k.1
  exact ⟨_,_,_,_,_,g,l,h,k⟩

theorem Twin.same (h : Twin Q e f x y) (k : Twin Q e f x z) : SameRow Q y z := by
  obtain ⟨_,_,_,_,g,r,j,t⟩ := h
  obtain ⟨_,_,_,_,g',r',j',t'⟩ := k
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves g g' (fun _ => Iff.rfl)
  obtain rfl := adjoint_unique p j j'
  obtain rfl := adjoint_unique p t t'
  exact p.labels r r'

theorem Twin.axis (h : Twin Q e f x y) (r : Radial Q e x) : Adjoint Q e f x y := by
  obtain ⟨_,_,_,_,g,l,c,d⟩ := h
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves (p.row_zero r) g (fun _ => Iff.rfl)
  have z := adjoint_unique p d (adjoint_zero p)
  rw [z] at l
  exact (p.incidence.strip _ _ _ p.origin l).symm ▸ c

theorem flag_lift : Lift Q e (Flag.point (Q:=Q) (e:=e) (f:=f)) := by
  constructor
  · intro x
    obtain ⟨y,t⟩ := twin_total p x
    exact ⟨⟨x,y,t⟩,rfl⟩
  · rintro ⟨x,y,s⟩ ⟨u,v,t⟩ rx (eq : x=u)
    subst u
    obtain rfl := adjoint_unique p (s.axis p rx) (t.axis p rx)
    rfl
  · rintro ⟨x,y,s⟩ ⟨u,v,t⟩ (eq : x=u) ne
    subst u
    apply p.thin (s.same p t)
    rintro rfl
    exact ne rfl

#print axioms Twin.reverse
#print axioms twin_total
#print axioms Twin.same
#print axioms Twin.axis
#print axioms flag_lift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
