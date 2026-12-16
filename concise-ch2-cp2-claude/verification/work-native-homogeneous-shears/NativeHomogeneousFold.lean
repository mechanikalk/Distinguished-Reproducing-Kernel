import NativeHomogeneousBalance
import NativeHomogeneousPanel

/-! Moving a factor from one axis to the other by shears. The order matters. These constructions do not require commutativity. -/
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

theorem panel_left (p : Spine Q e f o) (ba : Times Q e f b a z) :
    PanelMove Q e f o a b z e := by
  obtain ⟨rb,ra⟩ := product_axes ba
  rcases p.split rb with hb|nb
  · obtain rfl := p.pin hb
    exact panel_flat p ra rb (product_axis ba) (.inl rfl)
      (.inr rfl) (.inl (p.incidence.rays.single ba (p.times_zero_left ra)))
  obtain ⟨_,_,_,bl,lb,_⟩ := p.two_sided_inverse rb nb
  exact panel_balance p ba lb bl lb

theorem panel_right (p : Spine Q e f o) (ab : Times Q e f a b z) :
    PanelMove Q e f o a b e z := by
  obtain ⟨ra,rb⟩ := product_axes ab
  rcases p.split ra with ha|na
  · obtain rfl := p.pin ha
    exact panel_flat p ra rb (.inl rfl) (product_axis ab)
      (.inl rfl) (.inr (p.incidence.rays.single ab (p.times_zero_left rb)))
  obtain ⟨_,_,_,al,la,_⟩ := p.two_sided_inverse ra na
  exact panel_balance p la ab la al

theorem panel_unfold (p : Spine Q e f o) (ab : Times Q e f a b z) :
    PanelMove Q e f o e z a b := by
  obtain ⟨ra,rb⟩ := product_axes ab
  rcases p.split ra with ha|na
  · obtain rfl := p.pin ha
    exact panel_flat p (.inl rfl) (product_axis ab) ra rb
      (.inr (p.incidence.rays.single ab (p.times_zero_left rb))) (.inl rfl)
  obtain ⟨_,_,_,al,la,_⟩ := p.two_sided_inverse ra na
  exact panel_balance p (p.unit_right ra) (p.inverse_undo la ab) al la

theorem panel_open (p : Spine Q e f o) (ba : Times Q e f b a z) :
    PanelMove Q e f o z e a b := by
  obtain ⟨rb,ra⟩ := product_axes ba
  rcases p.split rb with hb|nb
  · obtain rfl := p.pin hb
    exact panel_flat p (product_axis ba) (.inl rfl) ra rb
      (.inl (p.incidence.rays.single ba (p.times_zero_left ra))) (.inr rfl)
  obtain ⟨_,_,_,bl,lb,_⟩ := p.two_sided_inverse rb nb
  exact panel_balance p (p.inverse_undo lb ba) (p.unit_right rb) lb bl

#print axioms panel_left
#print axioms panel_right
#print axioms panel_unfold
#print axioms panel_open
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
