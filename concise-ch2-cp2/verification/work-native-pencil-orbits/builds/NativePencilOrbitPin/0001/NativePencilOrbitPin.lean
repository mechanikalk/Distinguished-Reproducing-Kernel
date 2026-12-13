import NativePencilOrbitAxis

/-! Exact equality is needed only on the distinguished line. The homogeneity test then supplies the weaker global separation of rows. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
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

theorem Spine.axis_unique (rx : Radial Q e x) (ry : Radial Q e y) (s : Same Q e x y) : x=y := by

  have left (a b : X) (ra : Radial Q e a) (rb : Radial Q e b) (na : ¬ Origin Q a)
      (eq : Same Q e a b) : a=b := by
    apply ((p.pencil ra na b).mpr rb).resolve_right
    intro no
    exact na fun k hit => by
      obtain ⟨_,ru,u⟩ := p.read k
      have edge := p.reverse ru ((u _ ra).mpr (p.reverse ra hit))
      exact no ⟨_,edge,(eq _ ru).mp edge⟩
  rcases rx with rfl|nx
  · exact left _ _ (.inl rfl) ry p.unit s
  rcases ry with rfl|ny
  · exact (left _ _ (.inl rfl) (.inr nx) p.unit (flip s)).symm
  exact left _ _ (.inr nx) (.inr ny) (fun h => p.unit h) s

#print axioms Spine.axis_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
