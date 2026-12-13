import NativePencilOrbitDiagonal

/-! Exact equality is only needed on the marked line. Homogeneity then rules out demonstrably distinct copies of one row. -/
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
  rcases p.split rx with hx|nx
  · obtain rfl := p.pin hx
    exact (p.silent ry s).symm
  apply ((p.pencil rx nx y).mpr ry).resolve_right
  intro no
  apply nx
  intro k hit
  obtain ⟨_,ru,u⟩ := p.read k
  have edge := p.reverse ru ((u _ rx).mpr (p.reverse rx hit))
  exact no ⟨_,edge,(s _ ru).mp edge⟩

theorem Spine.axis (ra : Radial Q e a) (s : SameRow Q x a) : x=a :=
  p.axis_unique ((p.aligned_axis x).mp ⟨_,ra,fun t => (s t).symm⟩) ra (fun t _ => s t)

theorem Spine.thin : Thin Q := by
  intro x y same
  obtain ⟨_,u,d,dx,r,back⟩ := p.orbits x
  obtain ⟨v,dy⟩ := d.left y
  apply back
  have rows : SameRow Q v u := by
    intro w
    obtain ⟨_,dw⟩ := d.right w
    exact (d.edge dy dw).symm.trans ((same _).symm.trans (d.edge dx dw))
  exact p.axis r rows ▸ dy

theorem Spine.detect (test : ∀ t, Radial Q e t ∨ Radial Q f t → ¬ Q x t) : Origin Q x := by
  have a : Same Q e o x := fun t rt =>
    ⟨fun h => (p.origin _ h).elim,fun h => (test t (.inl rt) h).elim⟩
  have b : Same Q f o x := fun t rt =>
    ⟨fun h => (p.origin _ h).elim,fun h => (test t (.inr rt) h).elim⟩
  exact fun t h => p.origin t ((p.separate a b t).mpr h)

theorem Spine.symmetric (hit : Q x y) : Q y x := by
  obtain ⟨_,_,g,dx,rx⟩ := p.orbits.transitive x
  obtain ⟨_,dy⟩ := g.left y
  exact (g.edge dy dx).mpr (p.reverse rx ((g.edge dx dy).mp hit))

#print axioms Spine.axis_unique
#print axioms Spine.axis
#print axioms Spine.thin
#print axioms Spine.detect
#print axioms Spine.symmetric
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
