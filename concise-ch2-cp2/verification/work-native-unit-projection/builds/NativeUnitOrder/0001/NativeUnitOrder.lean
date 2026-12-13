import NativePairedBook

/-! The cone of represented norms gives a partial order on the scalar line.
    Strictness means that the gap is live. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {Q : X → X → Prop}
variable {e f o x y z r s u v : X}

def NormBelow (Q : X → X → Prop) (e f x y : X) :=
  ∃ r, SquareValue Q e f r ∧ Plus Q e f x r y

theorem norm_refl (p : Spine Q e f o) (rx : Radial Q e x) : NormBelow Q e f x x :=
  ⟨o,⟨o,o,adjoint_zero p,p.times_zero_left (zero_axis p.origin)⟩,
    (Seed.moves p.incidence p.moves).plus_zero rx p.origin⟩

theorem norm_equal (p : Spine Q e f o) (v : Plus Q e f x r y) : x=y ↔ Origin Q r := by
  have m := Seed.moves p.incidence p.moves
  have rx := ((p.incidence.projective_plus p.moves _ _ _).mpr v).1
  constructor
  · rintro rfl
    exact m.cancel p.origin (m.plus_zero rx p.origin) v ▸ p.origin
  exact fun h => m.single p.origin (m.plus_zero rx h) v

theorem norm_strict (p : Spine Q e f o) (v : Plus Q e f x r y) : x≠y ↔ ¬ Origin Q r :=
  not_congr (norm_equal p v)

theorem norm_antisymm (p : Spine Q e f o) (xy : NormBelow Q e f x y) (yx : NormBelow Q e f y x) :
    x=y := by
  obtain ⟨_,⟨_,_,h,n⟩,l⟩ := xy
  obtain ⟨_,⟨_,_,k,b⟩,r⟩ := yx
  obtain ⟨_,s⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (product_axis n) (product_axis b)
  have zero := (norm_equal p (add_chain p l s r)).mp rfl
  obtain rfl := p.pin (anisotropic p h k n b s zero).1
  exact (norm_equal p l).mpr ((p.incidence.rays.single (p.times_zero_left h.1) n) ▸ p.origin)

theorem norm_trans (p : Spine Q e f o) (a : Anchor Q e)
    (xy : NormBelow Q e f x y) (yz : NormBelow Q e f y z) : NormBelow Q e f x z := by
  obtain ⟨_,h,l⟩ := xy
  obtain ⟨_,k,r⟩ := yz
  have conv := p.incidence.projective_plus p.moves
  obtain ⟨_,s⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    ((conv _ _ _).mpr l).2.1 ((conv _ _ _).mpr r).2.1
  exact ⟨_,square_sum p a h k s,add_chain p l s r⟩

theorem norm_add_iff (p : Spine Q e f o) (l : Plus Q e f z x u) (r : Plus Q e f z y v) :
    NormBelow Q e f u v ↔ NormBelow Q e f x y := by
  have m := Seed.moves p.incidence p.moves
  have conv := p.incidence.projective_plus p.moves
  constructor
  · rintro ⟨_,h,k⟩
    obtain ⟨_,s⟩ := m.sum_exists p.origin ((conv _ _ _).mpr l).2.1 ((conv _ _ _).mpr k).2.1
    exact ⟨_,h,m.cancel p.origin (add_chain p l s k) r ▸ s⟩
  rintro ⟨_,h,k⟩
  obtain ⟨_,s⟩ := m.sum_exists p.origin l.1 ((conv _ _ _).mpr k).2.1
  exact ⟨_,h,p.plus_assoc l k s r ▸ s⟩

theorem norm_mul (p : Spine Q e f o) (m : NormsCentral Q e f) (sq : SquareValue Q e f z)
    (l : Times Q e f z x u) (r : Times Q e f z y v) (xy : NormBelow Q e f x y) :
    NormBelow Q e f u v := by
  obtain ⟨_,h,k⟩ := xy
  obtain ⟨_,t⟩ := p.product (product_axes l).1 ((p.incidence.projective_plus p.moves _ _ _).mpr k).2.1
  exact ⟨_,square_product p m sq h t,p.left_dist k l t r⟩

theorem norm_mul_iff (p : Spine Q e f o) (m : NormsCentral Q e f) (sq : SquareValue Q e f z)
    (nz : ¬ Origin Q z) (l : Times Q e f z x u) (r : Times Q e f z y v) :
    NormBelow Q e f u v ↔ NormBelow Q e f x y := by
  obtain ⟨_,_,_,zi,iz,_⟩ := p.two_sided_inverse (product_axes l).1 nz
  exact ⟨norm_mul p m (square_inverse p m sq zi) (p.inverse_undo iz l) (p.inverse_undo iz r),
    norm_mul p m sq l r⟩

#print axioms NormBelow
#print axioms norm_refl
#print axioms norm_equal
#print axioms norm_strict
#print axioms norm_antisymm
#print axioms norm_trans
#print axioms norm_add_iff
#print axioms norm_mul
#print axioms norm_mul_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
