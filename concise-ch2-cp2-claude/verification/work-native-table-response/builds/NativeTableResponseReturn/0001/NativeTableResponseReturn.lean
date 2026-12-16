import NativeTableResponseAdvance

/-! Alternating the order of the dilations gives the two diagonal factors in the axial response, even with noncommuting scalars. -/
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

theorem return_iff (u : Dilation Q U) (v : Dilation Q V) (ux : U e x) (vk : V e k)
    (xk : Times Q e f x k a) (kx : Times Q e f k x b)
    (ea : Plus Q e f e a h) (eb : Plus Q e f e b t)
    (ht : Times Q e f h t l) (lh : Times Q e f l h w) :
    Return Q e U V z ↔ z=w := by
  have first : Advance Q e U V e h :=
    (advance_iff p u v ux vk xk ea (.inl rfl)).mpr (p.unit_right ea.1)
  obtain ⟨n,th⟩ := p.product eb.1 ea.1
  have second := (advance_iff p v u vk ux kx eb ea.1).mpr th
  obtain ⟨_,hn⟩ := p.product ea.1 (product_axis th)
  have third := (advance_iff p u v ux vk xk ea (product_axis th)).mpr hn
  obtain rfl := p.mul_assoc ht th lh hn
  constructor
  · rintro ⟨_,_,r,s,g⟩
    obtain rfl := p.incidence.rays.single ((advance_iff p u v ux vk xk ea (.inl rfl)).mp r)
      (p.unit_right ea.1)
    obtain rfl := p.incidence.rays.single ((advance_iff p v u vk ux kx eb ea.1).mp s) th
    exact p.incidence.rays.single ((advance_iff p u v ux vk xk ea (product_axis th)).mp g) hn
  · rintro rfl
    exact ⟨_,_,first,second,third⟩

#print axioms return_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
