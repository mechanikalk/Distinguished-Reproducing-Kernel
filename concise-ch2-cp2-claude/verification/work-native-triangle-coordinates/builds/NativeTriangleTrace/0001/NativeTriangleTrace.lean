import NativeTriangleBase

/-! Halve the trace using geometric division by the doubled unit. No commutativity or selected imaginary point is required. -/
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


def HalfTrace (Q : X → X → Prop) (e f x a : X) :=
  ∃ u t, Adjoint Q e f x u ∧ Plus Q e f x u t ∧ Plus Q e f a a t

variable (p : Spine Q e f o)
include p

theorem bisect_scalar (rx : Radial Q e x) : ∃ a, Plus Q e f a a x := by
  have re : Radial Q e e := .inl rfl
  obtain ⟨d,two⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin re re
  have nd : ¬ Origin Q d := fun g => p.not_two ⟨_,g,two⟩
  obtain ⟨_,r,m,_⟩ := p.divide_right two.1 nd rx
  exact ⟨_,p.left_dist two (p.unit_right r) (p.unit_right r) m⟩

theorem bisect_unique (sa : Plus Q e f a a x) (sb : Plus Q e f b b x) : a=b := by
  have re : Radial Q e e := .inl rfl
  obtain ⟨d,two⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin re re
  have nd : ¬ Origin Q d := fun g => p.not_two ⟨_,g,two⟩
  have prod {a} (s : Plus Q e f a a x) : Times Q e f a d x := by
    have r := ((p.incidence.projective_plus p.moves _ _ _).mpr s).1
    obtain ⟨_,m⟩ := p.product r two.1
    exact p.incidence.single p.moves (p.left_dist two (p.unit_right r) (p.unit_right r) m) s ▸ m
  exact p.cancel_right nd (prod sa) (prod sb)

theorem trace_exists (rx : Radial Q e x) : ∃ a, HalfTrace Q e f x a := by
  obtain ⟨_,ax⟩ := adjoint_exists p rx
  obtain ⟨_,s⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin rx ax.1
  obtain ⟨_,d⟩ := bisect_scalar p s.1
  exact ⟨_,_,_,ax,s,d⟩

theorem HalfTrace.unique (r : HalfTrace Q e f x a) (s : HalfTrace Q e f x b) : a=b := by
  obtain ⟨_,_,ax,t,d⟩ := r
  obtain ⟨_,_,ay,u,g⟩ := s
  obtain rfl := adjoint_unique p ax ay
  exact bisect_unique p d (p.incidence.single p.moves u t ▸ g)

theorem HalfTrace.fixed (r : HalfTrace Q e f x a) : Adjoint Q e f a a := by
  obtain ⟨u,t,ax,s,d⟩ := r
  have ops := Seed.moves p.incidence p.moves
  have tr := ax.add p (ax.reverse p) s (ops.commute p.origin s)
  obtain ⟨_,v⟩ := adjoint_exists p ((p.incidence.projective_plus p.moves _ _ _).mpr d).1
  obtain ⟨_,g⟩ := ops.sum_exists p.origin v.1 v.1
  obtain rfl := adjoint_unique p tr (v.add p v d g)
  exact bisect_unique p g d ▸ v

#print axioms HalfTrace
#print axioms bisect_scalar
#print axioms bisect_unique
#print axioms trace_exists
#print axioms HalfTrace.unique
#print axioms HalfTrace.fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
