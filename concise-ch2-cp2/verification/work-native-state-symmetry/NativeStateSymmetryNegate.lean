import NativeStateSymmetryBase

/-! The sum-to-origin relation preserves the entire projective pairing.
It reverses itself, and its square is exactly coincidence of rows. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidencePlane (Origin Radial Same Grid Plus Times)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q P M N D : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

variable {a' b' c' d d' : X}
variable (p : Spine Q e f o)
include p

theorem negate_reverse (s : IntrinsicSum Q x y o) : IntrinsicSum Q y x o := by
  obtain ⟨_,_,_,_,_,_,gx,gy,t,u,go⟩ := (p.incidence.intrinsic_sum p.moves _ _ _).mpr s
  have ops := Seed.moves p.incidence p.moves
  exact (p.incidence.intrinsic_sum p.moves _ _ _).mp
    ⟨_,_,_,_,_,_,gy,gx,ops.commute p.origin t,ops.commute p.origin u,go⟩

theorem negate_coords (gx : Grid Q e f a b x) (gy : Grid Q e f c d y)
    (s : IntrinsicSum Q x y o) : Plus Q e f a c o ∧ Plus Q e f b d o := by
  obtain ⟨_,h,t⟩ := s
  exact p.incidence.sum_coords p.moves h gx gy (p.row_zero (zero_axis p.origin)) t

theorem negate_factors (ac : Plus Q e f a a' o) (bd : Plus Q e f b b' o)
    (j : Adjoint Q e f b c) (k : Adjoint Q e f b' d)
    (m : Times Q e f a c t) (n : Times Q e f a' d u) : t = u := by
  obtain ⟨_,hz,op⟩ := j.negative p k ⟨o,p.origin,bd⟩
  exact opposite_factors p ac (p.pin hz ▸ op) m n

theorem negate_pairing (s : IntrinsicSum Q x u o) (t : IntrinsicSum Q y v o) (z : X) :
    Projective.pairing Q e x y z ↔ Projective.pairing Q e u v z := by
  obtain ⟨_,_,gx⟩ := p.cover x
  obtain ⟨_,_,gy⟩ := p.cover y
  obtain ⟨_,_,gu⟩ := p.cover u
  obtain ⟨_,_,gv⟩ := p.cover v
  obtain ⟨sx,sy⟩ := negate_coords p gx gu s
  obtain ⟨tx,ty⟩ := negate_coords p gy gv t
  obtain ⟨_,j⟩ := adjoint_exists p gy.1
  obtain ⟨_,k⟩ := adjoint_exists p gy.2.1
  obtain ⟨_,l⟩ := adjoint_exists p gv.1
  obtain ⟨_,h⟩ := adjoint_exists p gv.2.1
  obtain ⟨_,m⟩ := p.product gx.1 j.1
  obtain ⟨_,n⟩ := p.product gx.2.1 k.1
  obtain ⟨_,m'⟩ := p.product gu.1 l.1
  obtain ⟨_,n'⟩ := p.product gu.2.1 h.1
  obtain rfl := negate_factors p sx tx j l m m'
  obtain rfl := negate_factors p sy ty k h n n'
  obtain ⟨_,sum⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (product_axis m) (product_axis n)
  have left := pair_grid p gx gy j k m n sum
  have right := pair_grid p gu gv l h m' n' sum
  exact ⟨fun a => pair_unique p left a ▸ right,fun b => pair_unique p right b ▸ left⟩

theorem negate_bridge : Bridge Q Q (fun x y => IntrinsicSum Q x y o) := by
  have total (x : X) : ∃ y, IntrinsicSum Q x y o :=
    ((p.incidence.point_sum p.moves).onto x o).imp
      fun _ => (p.incidence.intrinsic_sum p.moves _ _ _).mp
  refine ⟨total,fun y => (total y).imp fun _ => negate_reverse p,?_⟩
  intro x y u v s t
  obtain ⟨_,_,a,_⟩ := pair_value p x y
  exact (pair_hit p a).trans (pair_hit p ((negate_pairing p s t _).mp a)).symm

theorem negate_square (x z : X) :
    (∃ y, IntrinsicSum Q x y o ∧ IntrinsicSum Q y z o) ↔ SameRow Q x z := by
  obtain ⟨_,_,gx⟩ := p.cover x
  obtain ⟨_,_,gz⟩ := p.cover z
  constructor
  · rintro ⟨y,s,t⟩
    obtain ⟨_,_,gy⟩ := p.cover y
    obtain ⟨a,b⟩ := negate_coords p gy gx (negate_reverse p s)
    obtain ⟨c,d⟩ := negate_coords p gy gz t
    have ops := Seed.moves p.incidence p.moves
    obtain rfl := ops.cancel p.origin a c
    obtain rfl := ops.cancel p.origin b d
    exact p.labels gx gz
  · intro rows
    obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gx gz rows
    obtain ⟨y,s⟩ := (negate_bridge p).left x
    obtain ⟨_,_,gy⟩ := p.cover y
    obtain ⟨a,b⟩ := negate_coords p gy gx (negate_reverse p s)
    exact ⟨y,s,(p.incidence.intrinsic_sum p.moves _ _ _).mp
      ⟨_,_,_,_,_,_,gy,gz,a,b,p.row_zero (zero_axis p.origin)⟩⟩

theorem negate_parallel : Generation.Parallel Q (fun x y => IntrinsicSum Q x y o) := by
  have d := negate_bridge p
  refine ⟨d.left,d.right,?_⟩
  intro k x y u v nk s t
  have r := p.incidence.point_sum p.moves
  have sub {a b c d : X} (h : IntrinsicSum Q a c o) (l : IntrinsicSum Q b d o)
      (eq : Same Q k a b) : Same Q k c d := by
    obtain ⟨_,w⟩ := r.total a d
    have ac := (p.incidence.intrinsic_sum p.moves _ _ _).mpr h
    have bd := (p.incidence.intrinsic_sum p.moves _ _ _).mpr l
    exact r.back nk ac w (r.compatible nk (flip eq) ident bd w)
  exact ⟨sub s t,sub (negate_reverse p s) (negate_reverse p t)⟩

theorem opposite_bridge_of_spine (neg : Projective.opposite Q e e a) :
    ∃ D, Bridge Q Q D ∧ D e a := by
  obtain ⟨_,hz,_,_,_,s⟩ := neg
  exact ⟨_,negate_bridge p,p.pin hz ▸ s⟩

theorem opposite_bridge (_h : Anchor Q e) (_c : Polar.Central Q e o)
    (neg : Projective.opposite Q e e a) : ∃ D, Bridge Q Q D ∧ D e a :=
  opposite_bridge_of_spine p neg

#print axioms negate_reverse
#print axioms negate_coords
#print axioms negate_factors
#print axioms negate_pairing
#print axioms negate_bridge
#print axioms negate_square
#print axioms negate_parallel
#print axioms opposite_bridge_of_spine
#print axioms opposite_bridge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
