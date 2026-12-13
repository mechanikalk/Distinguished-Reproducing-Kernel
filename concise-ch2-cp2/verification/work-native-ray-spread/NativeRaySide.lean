import NativeRayChange
import NativeRayZero
import NativeRayValue

/-! The zero test identifies whole directions up to equal rows. Side quadrance is the diagonal of a displacement, independent of its representative. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q s t u v a b r z w k n : X}

open PencilMoves (product_axis)

def SideQuadrance (Q : X → X → Prop) (e x y q : X) :=
  ∃ u, IntrinsicSum Q x u y ∧ Projective.pairing Q e u u q

variable (p : Spine Q e f o)
include p

theorem ray_same (ny : ¬ Origin Q y) : RayReading Q e y y o e := by
  obtain ⟨_,_,yy,_⟩ := pair_value p y y
  obtain ⟨_,v⟩ := p.product yy.1 yy.1
  have nz := (diagonal_live p yy).mp ny
  exact (ray_balance p yy yy yy yy v v).mpr
    ⟨p.product_nonzero nz nz v,p.unit_left (product_axis v),
      (Seed.moves p.incidence p.moves).plus_zero (.inl rfl) p.origin⟩

theorem ray_zero_iff (anc : Anchor Q e) (c : Abelian Q e f)
    (g : RayReading Q e x y s t) : Origin Q s ↔ Aligned Q y x := by
  refine ⟨ray_aligned p anc c g,?_⟩
  intro h
  obtain ⟨nx,ny⟩ := ray_live p g
  exact (ray_single p (ray_change p c (ray_same p ny) nx h) g).1 ▸ p.origin

theorem side_read (sum : IntrinsicSum Q x u y) :
    SideQuadrance Q e x y q ↔ Projective.pairing Q e u u q := by
  refine ⟨?_,fun h => ⟨u,sum,h⟩⟩
  rintro ⟨v,k,vv⟩
  obtain ⟨_,_,uu,_⟩ := pair_value p u u
  obtain ⟨_,gap⟩ := (Seed.moves p.incidence p.moves).solve p.origin uu.1 vv.1
  rcases p.split ((p.incidence.projective_plus p.moves _ _ _).mpr gap).2.1 with z|nz
  · exact (norm_equal p gap).mpr z ▸ uu
  have ne := (norm_strict p gap).mpr nz
  exact False.elim (p.thin ((sum_laws p).cancel sum k (fun _ => Iff.rfl))
    (fun eq => ne (pair_unique p (eq ▸ uu) vv)))

theorem side_unique (x y : X) : AxisValue Q e (SideQuadrance Q e x y) := by
  obtain ⟨u,s⟩ := gap_displace p y x
  obtain ⟨_,_,uu,_⟩ := pair_value p u u
  exact ⟨_,uu.1,⟨u,s,uu⟩,fun _ g => pair_unique p ((side_read p s).mp g) uu⟩

theorem side_zero (h : SideQuadrance Q e x y q) : Origin Q q ↔ SameRow Q x y := by
  obtain ⟨u,g,uu⟩ := h
  constructor
  · intro z
    obtain rfl := p.pin z
    obtain rfl := p.pin (diagonal_null p uu)
    exact (sum_laws p).single ((sum_laws p).reversible.zero p.origin x).2 g
  intro r
  rcases p.split uu.1 with z|nz
  · exact z
  exact False.elim (((projection_distinct p g).mpr ((diagonal_live p uu).mpr nz)) r)

theorem side_norm (anc : Anchor Q e) (h : SideQuadrance Q e x y q) :
    SquareValue Q e f q := by
  obtain ⟨_,_,uu⟩ := h
  exact diagonal_square p anc uu

#print axioms SideQuadrance
#print axioms ray_same
#print axioms ray_zero_iff
#print axioms side_read
#print axioms side_unique
#print axioms side_zero
#print axioms side_norm
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
