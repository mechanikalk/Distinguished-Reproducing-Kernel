import NativePolarTransportTwin
import NativePolarTransportAdd
import NativePolarTransportCommute

/-! A swap on pairs represents the adjoint on both coordinates. The commutation condition allows the input points to be interchanged. -/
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

theorem Twin.respects (c : Abelian Q e f) (u : Twin Q e f x r) (v : Twin Q e f y s) :
    Q x y ↔ Q r s := by
  obtain ⟨_,_,_,_,gx,gr,l,h⟩ := u
  obtain ⟨_,_,_,_,gy,gs,i,j⟩ := v
  obtain ⟨_,a⟩ := p.product gx.1 gs.1
  obtain ⟨_,b⟩ := p.product gx.2.1 gs.2.1
  obtain ⟨_,sum⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (product_axis a) (product_axis b)
  have eq := evaluate_form p gs gr (l.reverse p) (h.reverse p) (c a) (c b) sum
  exact (evaluate_form p gx gy i j a b sum).trans (eq.symm.trans ⟨p.symmetric,p.symmetric⟩)

def Flag.turn (p : Spine Q e f o) (z : Flag Q e f) : Flag Q e f :=
  ⟨z.partner,z.point,z.matchPoint.reverse p⟩

def FlagPlane (Q : X → X → Prop) (e f : X) := Pull Q (Flag.point (Q:=Q) (e:=e) (f:=f))

def mirrorMap (p : Spine Q e f o) (c : Abelian Q e f) :
    Relabel (FlagPlane Q e f) (FlagPlane Q e f) where
  send := Flag.turn p
  inj := fun h => congrArg (Flag.turn p) h
  onto := fun y => ⟨y.turn p,rfl⟩
  respects := fun x y => by
    change Q x.point y.point ↔ Q x.partner y.partner
    exact x.matchPoint.respects p c y.matchPoint

def east (p : Spine Q e f o) : Flag Q e f :=
  ⟨e,e,_,_,_,_,p.row_zero (.inl rfl),p.row_zero (.inl rfl),adjoint_unit p,adjoint_zero p⟩

def north (p : Spine Q e f o) : Flag Q e f :=
  ⟨f,f,_,_,_,_,p.incidence.mark p.origin,p.incidence.mark p.origin,adjoint_zero p,adjoint_unit p⟩

def center (p : Spine Q e f o) : Flag Q e f :=
  ⟨o,o,_,_,_,_,p.row_zero (zero_axis p.origin),p.row_zero (zero_axis p.origin),
    adjoint_zero p,adjoint_zero p⟩

#print axioms Flag.turn
#print axioms FlagPlane
#print axioms mirrorMap
#print axioms east
#print axioms north
#print axioms center

theorem turn_twice (z : Flag Q e f) : (z.turn p).turn p=z := rfl

#print axioms Twin.respects
#print axioms turn_twice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
