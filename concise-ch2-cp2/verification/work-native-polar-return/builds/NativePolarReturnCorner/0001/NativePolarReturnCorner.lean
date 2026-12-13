import NativePolarReturnBranches

/-! The preservation of one corner, even up to its two readings, determines the sign of the returning symmetry and pins both axes. -/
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
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def KeepsCorner (Q : X → X → Prop) (e f : X) (D : X → X → Prop) :=
  ∃ x y, Corner Q e f x ∧ Corner Q e f y ∧ D x y

def ReturnsCorner (Q : X → X → Prop) (e f o : X) (D : X → X → Prop) :=
  PolarReturn Q e o D ∧ KeepsCorner Q e f D

theorem corner_sum (p : Spine Q e f o) (c : Corner Q e f k) : AddPoint Q e f e f k := by
  have z := (Seed.moves p.incidence p.moves).plus_zero (.inl rfl) p.origin
  exact ⟨_,_,_,_,_,_,p.row_zero (.inl rfl),p.incidence.mark p.origin,z,
    (Seed.moves p.incidence p.moves).commute p.origin z,Incidence.corner_grid c⟩

variable (p : Spine Q e f o) (h : ReturnsCorner Q e f o D)
include p h

theorem ReturnsCorner.pinned (d : D e u) : u=e := by
  obtain ⟨_,y,c,v,k⟩ := h.2
  have ru := h.1.pivot p d
  have nu : ¬ Origin Q u := fun z => p.unit ((h.1.1.origin d).mpr z)
  have w := h.1.1.same d d k c.1
  have a : Same Q e u y := fun t rt => w t ((p.pencil ru nu t).mpr rt)
  exact p.axis_unique ru (.inl rfl) (link a (flip v.1))

theorem ReturnsCorner.unit : D e e := by
  obtain ⟨_,d⟩ := h.1.1.left e
  exact h.pinned p d ▸ d

theorem ReturnsCorner.start : Start Q e f o :=
  h.1.start p ((h.1.sign p (h.unit p)).1.mp rfl)

theorem ReturnsCorner.other (df : D f y) : SameRow Q f y := by
  obtain ⟨x,z,c,v,k⟩ := h.2
  have sum := corner_sum p v
  have w := p.incidence.intrinsic_sum p.moves
  have out := (w _ _ _).mpr (push_sum h.1.1 (h.unit p) df k ((w _ _ _).mp (corner_sum p c)))
  have m := p.incidence.point_sum p.moves
  exact p.separate (m.back p.unit sum out ident) (m.back p.upright sum out ident)

#print axioms KeepsCorner
#print axioms ReturnsCorner
#print axioms corner_sum
#print axioms ReturnsCorner.pinned
#print axioms ReturnsCorner.unit
#print axioms ReturnsCorner.start
#print axioms ReturnsCorner.other
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
