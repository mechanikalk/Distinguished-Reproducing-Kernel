import NativeTriangleTrace

/-! The fixed part is half the trace. The remainder changes sign under the adjoint. Dividing it by a quarter turn produces a second fixed coefficient. -/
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


variable (p : Spine Q e f o)
include p

theorem HalfTrace.remainder (h : HalfTrace Q e f x a) :
    ∃ u v, Adjoint Q e f u v ∧ Plus Q e f u v o ∧ Plus Q e f a u x := by
  have ops := Seed.moves p.incidence p.moves
  have ha := h.fixed p
  obtain ⟨y,_,ax,t,d⟩ := h
  obtain ⟨u,au⟩ := ops.solve p.origin ha.radial ax.radial
  obtain ⟨v,uv⟩ := adjoint_exists p ((p.incidence.projective_plus p.moves _ _ _).mpr au).2.1
  obtain ⟨_,av⟩ := ops.sum_exists p.origin ha.radial uv.1
  obtain rfl := adjoint_unique p ax (ha.add p uv au av)
  obtain ⟨_,z⟩ := ops.sum_exists p.origin uv.radial uv.1
  have dz := p.plus_medial d z au av t
  exact ⟨u,v,uv,ops.cancel p.origin dz (ops.plus_zero d.1 p.origin) ▸ z,au⟩

theorem skew_coordinate (c : Abelian Q e f) (phase : AxialPhase Q e f o i)
    (uv : Adjoint Q e f u v) (s : Plus Q e f u v o) :
    ∃ b, Adjoint Q e f b b ∧ Times Q e f i b u := by
  obtain ⟨j,ai,m,n⟩ := phase
  obtain ⟨_,ju⟩ := p.product ai.1 uv.radial
  obtain ⟨_,iu⟩ := p.product ai.radial uv.radial
  obtain ⟨_,iv⟩ := p.product ai.radial uv.1
  have t := p.right_dist n iu ju (p.times_zero_left uv.radial)
  have w := p.left_dist s iu iv (p.times_zero_right ai.radial)
  have eq := (Seed.moves p.incidence p.moves).cancel p.origin w t
  exact ⟨_,(ai.reverse p).product p uv ju (eq ▸ c iv),p.inverse_undo m ju⟩

theorem cartesian_exists (c : Abelian Q e f) (phase : AxialPhase Q e f o i) (rx : Radial Q e x) :
    ∃ a b, Cartesian Q e f i x a b := by
  obtain ⟨a,h⟩ := trace_exists p rx
  obtain ⟨_,_,uv,s,au⟩ := h.remainder p
  obtain ⟨_,hb,ib⟩ := skew_coordinate p c phase uv s
  exact ⟨a,_,h.fixed p,hb,_,ib,au⟩

theorem cartesian_point (ri : Radial Q e i) (ha : Adjoint Q e f a a) (hb : Adjoint Q e f b b) :
    ∃ x, Cartesian Q e f i x a b ∧ ∀ y, Cartesian Q e f i y a b → y=x := by
  obtain ⟨_,ib⟩ := p.product ri hb.radial
  obtain ⟨_,s⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin ha.radial (product_axis ib)
  have h : Cartesian Q e f i _ a b := ⟨ha,hb,_,ib,s⟩
  exact ⟨_,h,fun _ k => k.single p h⟩

#print axioms HalfTrace.remainder
#print axioms skew_coordinate
#print axioms cartesian_exists
#print axioms cartesian_point
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
