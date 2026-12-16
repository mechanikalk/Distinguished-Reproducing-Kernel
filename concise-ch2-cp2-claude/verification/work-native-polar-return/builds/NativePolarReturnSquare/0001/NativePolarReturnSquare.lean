import NativePolarReturnLaw

/-! The image of the pivot lies on its axis and squares to the pivot. The argument uses both directions of return and the same bridge at every cell. -/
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
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

variable (p : Spine Q e f o) (h : PolarReturn Q e o D)
include p h

theorem PolarReturn.touch : ∃ x, Radial Q e x ∧ Q e x := by
  obtain ⟨z,v⟩ := (half_turn p).1.total e
  obtain ⟨_,dx⟩ := h.1.right z
  exact ⟨_,(responds_unit h.2 dx).mpr v⟩

theorem PolarReturn.pivot (d : D e u) : Radial Q e u := by
  obtain ⟨x,r,k⟩ := h.touch p
  obtain ⟨_,m,mo,me⟩ := p.normalize r (fun z => z e (p.symmetric k))
  obtain ⟨_,w⟩ := m.total u
  have v := (h.2 m mo me d w).mp ⟨.inl rfl,p.symmetric k⟩
  exact p.parallel_axis (parallel_reverse m) mo (half_axis p v) w

theorem PolarReturn.negative (d : D e u) (v : HalfTurn Q u y) : Q y e := by
  obtain ⟨z,b⟩ := (half_turn p).1.total e
  obtain ⟨_,dx⟩ := h.1.right z
  have w := (h.1.edge d dx).mp ((responds_unit h.2 dx).mpr b).2
  exact ((negate_bridge p).edge ((half_iff p _ _).mp v)
    (negate_reverse p ((half_iff p _ _).mp b))).mp w

theorem PolarReturn.square (d : D e u) : Times Q e f u u e := by
  obtain ⟨v,s⟩ := (half_turn p).1.total u
  have ru := h.pivot p d
  have plus := half_plus p ru s
  have rv := ((p.incidence.projective_plus p.moves _ _ _).mpr plus).2.1
  have k := h.negative p d s
  obtain ⟨_,m,mo,me⟩ := p.normalize rv (fun z => z e k)
  obtain ⟨_,w⟩ := m.total u
  have r := (h.2 m mo me d w).mp ⟨.inl rfl,k⟩
  obtain ⟨_,g⟩ := p.product ru ru
  have l := p.right_dist plus g (p.parallel_product m mo me ru w) (p.times_zero_left ru)
  have ops := Seed.moves p.incidence p.moves
  exact ops.cancel p.origin (ops.commute p.origin l)
    (ops.commute p.origin (half_plus p (.inl rfl) r)) ▸ g

#print axioms PolarReturn.touch
#print axioms PolarReturn.pivot
#print axioms PolarReturn.negative
#print axioms PolarReturn.square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
