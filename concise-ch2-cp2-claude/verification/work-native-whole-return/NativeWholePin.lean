import NativeCompleteBook

/-! One nonzero pinned axial output detects commutativity. -/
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

/- Write t = (xy)u. Unfold it as x and yu, balance by y and its inverse,
then fold back to (yx)u. Pinning this output allows cancellation of u. -/
theorem pin_at_abelian (p : Spine Q e f o) (rt : Radial Q e t) (nt : ¬ Origin Q t)
    (pin : ∀ z, PanelMove Q e f o t e z e → z=t) : Abelian Q e f := by
  intro x y z xy
  obtain ⟨rx,ry⟩ := product_axes xy
  rcases p.split rx with hx|nx
  · obtain rfl := p.pin hx
    exact (p.incidence.rays.single (p.times_zero_left ry) xy) ▸ p.times_zero_right ry
  rcases p.split ry with hy|ny
  · obtain rfl := p.pin hy
    exact (p.incidence.rays.single (p.times_zero_right rx) xy) ▸ p.times_zero_left rx
  obtain ⟨_,_,ni,zi,_,_⟩ := p.two_sided_inverse (product_axis xy) (p.product_nonzero nx ny xy)
  obtain ⟨_,_,_,yj,jy,_⟩ := p.two_sided_inverse ry ny
  obtain ⟨_,iu⟩ := p.product (product_axes zi).2 rt
  have zu := p.inverse_undo zi iu
  obtain ⟨_,yu⟩ := p.product ry (product_axis iu)
  obtain ⟨_,yx⟩ := p.product ry rx
  obtain ⟨_,w⟩ := p.product (product_axis yx) (product_axis iu)
  have start := panel_trans p (panel_right p (p.unit_right rt))
    (panel_unfold p (commute_reassociate p xy yu zu))
  have move := panel_balance p yx (p.inverse_undo jy yu) yj jy
  have finish := panel_trans p (panel_right p w) (panel_left p (p.unit_right (product_axis w)))
  have eq := pin _ (panel_trans p start (panel_trans p move finish))
  exact p.cancel_right (p.product_nonzero ni nt iu) (eq ▸ w) zu ▸ yx

#print axioms pin_at_abelian
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
