import NativeHomogeneousFold
import NativeHomogeneousFrame

/-! A loop changes the first slot by the commutator of any two live scalars. A fixed reading at the identity frame suffices to make every product commute. -/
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
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def FramePin (Q : X → X → Prop) (e f o : X) :=
  ∀ z, FrameRead Q e f o e z → z=e

theorem commutator_path (p : Spine Q e f o) (xy : Times Q e f x y z)
    (yx : Times Q e f y x w) (zv : Times Q e f z v e) (vw : Times Q e f v w t) :
    FrameRead Q e f o e t := by
  refine ⟨product_axis vw,fun A h start => ?_⟩
  have first := h.back (panel_unfold p zv) start
  have second := h.front (panel_unfold p xy) first
  have third := h.front (panel_left p yx) second
  exact h.outer (panel_left p vw) third

theorem frame_abelian (p : Spine Q e f o) (pin : FramePin Q e f o) :
    Abelian Q e f := by
  intro x y z xy
  obtain ⟨rx,ry⟩ := product_axes xy
  rcases p.split rx with hx|nx
  · obtain rfl := p.pin hx
    exact (p.incidence.rays.single (p.times_zero_left ry) xy) ▸ p.times_zero_right ry
  rcases p.split ry with hy|ny
  · obtain rfl := p.pin hy
    exact (p.incidence.rays.single (p.times_zero_right rx) xy) ▸ p.times_zero_left rx
  obtain ⟨_,yx⟩ := p.product ry rx
  obtain ⟨_,rv,nv,zv,vz,_⟩ := p.two_sided_inverse (product_axis xy) (p.product_nonzero nx ny xy)
  obtain ⟨_,vw⟩ := p.product rv (product_axis yx)
  have t := pin _ (commutator_path p xy yx zv vw)
  exact (cancel_factor p.incidence.rays nv (t ▸ vw) vz) ▸ yx

theorem frame_cube (p : Spine Q e f o) (cube : Cube Q e x z) :
    FrameRead Q e f o x z := by
  obtain ⟨_,u,v⟩ := cube
  have mul := p.incidence.projective_times p.moves
  have xx := (mul _ _ _).mp u
  have wx := (mul _ _ _).mp v
  refine ⟨product_axis wx,fun A h start => ?_⟩
  exact h.front (panel_left p wx) (h.back (panel_left p xx) start)

theorem frame_exists (p : Spine Q e f o) (rx : Radial Q e x) :
    ∃ z, FrameRead Q e f o x z := by
  obtain ⟨_,xx⟩ := p.product rx rx
  obtain ⟨_,wx⟩ := p.product (product_axis xx) rx
  have mul := p.incidence.projective_times p.moves
  exact ⟨_,frame_cube p ⟨_,(mul _ _ _).mpr xx,(mul _ _ _).mpr wx⟩⟩

#print axioms FramePin
#print axioms commutator_path
#print axioms frame_abelian
#print axioms frame_cube
#print axioms frame_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
