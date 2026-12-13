import NativeTableResponseSilent
import NativeTableResponseLinear
import NativeTableResponseColumn

/-! For x=(a,b) and y=(1,k*) with a+bk=0 the two images have columns (1+a,b) and (ka,1+kb). -/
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

theorem flat_value (h : Flat Q e f) (ak : Times Q e f b k l) (zero : Plus Q e f a l o)
    (ka : Times Q e f k a c) (kb : Times Q e f k b d) : Summand Q e f a b c d := by
  have one : Radial Q e e := .inl rfl
  have m := Seed.moves p.incidence p.moves
  have rk := (product_axes ka).1
  have ra := (product_axes ka).2
  have rb := (product_axes kb).2
  obtain ⟨t,j⟩ := adjoint_exists p rk
  obtain ⟨x,g⟩ := p.incidence.make p.moves ra rb
  obtain ⟨y,s⟩ := p.incidence.make p.moves one j.1
  have pair := pair_grid p g s (adjoint_unit p) (j.reverse p) (p.unit_right ra) ak zero
  have fixed := h x y ((silent_iff p (column_live p s)).mpr pair)
  obtain ⟨pe,pf⟩ := polar_column p s (j.reverse p)
  obtain ⟨u,ea⟩ := m.sum_exists p.origin one ra
  obtain ⟨v,ed⟩ := m.sum_exists p.origin one (product_axis kb)
  obtain ⟨r,gr⟩ := p.incidence.make p.moves ea.1 rb
  obtain ⟨w,gw⟩ := p.incidence.make p.moves (product_axis ka) (product_axis kb)
  obtain ⟨z,gz⟩ := p.incidence.make p.moves (product_axis ka) ed.1
  have first := tangent_unit p pair pe
    (show Scale Q e f e x x from ⟨one,_,_,_,_,g,p.unit_left ra,p.unit_left rb,g⟩)
    (show AddPoint Q e f e x r from ⟨_,_,_,_,_,_,p.row_zero one,g,ea,
      m.commute p.origin (m.plus_zero rb p.origin),gr⟩)
  have second := tangent_unit p pair pf
    (show Scale Q e f k x w from ⟨rk,_,_,_,_,g,ka,kb,gw⟩)
    (show AddPoint Q e f f w z from ⟨_,_,_,_,_,_,p.incidence.mark p.origin,gw,
      m.commute p.origin (m.plus_zero (product_axis ka) p.origin),ed,gz⟩)
  obtain ⟨_,uv⟩ := p.product ea.1 ed.1
  obtain ⟨_,bc⟩ := p.product rb (product_axis ka)
  obtain ⟨j',sub⟩ := m.solve p.origin (product_axis bc) (product_axis uv)
  have eq := fixed r z j' first second ⟨_,_,_,_,_,_,gr,gz,uv,bc,sub⟩
  exact ⟨_,_,_,_,ea,ed,uv,bc,eq.symm ▸ sub⟩

#print axioms flat_value
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
