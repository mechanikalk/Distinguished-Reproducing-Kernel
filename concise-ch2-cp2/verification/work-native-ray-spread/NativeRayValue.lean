import NativeRayBase

/-! Every live pair has a unique spread and overlap. Both outputs are represented norms. Perpendicularity means that the entire other pencil is silent. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q s t u v a b r z w k n : X}

open PencilMoves (product_axis zero_axis)
variable (p : Spine Q e f o)
include p

theorem ray_total (nx : ¬ Origin Q x) (ny : ¬ Origin Q y) : ∃ s t, RayReading Q e x y s t := by
  obtain ⟨_,_,xx,_⟩ := pair_value p x x
  obtain ⟨_,_,yy,_⟩ := pair_value p y y
  obtain ⟨_,_,xy,_⟩ := pair_value p x y
  obtain ⟨_,_,yx,_⟩ := pair_value p y x
  obtain ⟨_,den⟩ := p.product xx.1 yy.1
  obtain ⟨_,cross⟩ := p.product xy.1 yx.1
  have live := p.product_nonzero ((diagonal_live p xx).mp nx) ((diagonal_live p yy).mp ny) den
  obtain ⟨_,rt,td,_⟩ := p.divide_right (product_axis den) live (product_axis cross)
  obtain ⟨_,ts⟩ := (Seed.moves p.incidence p.moves).solve p.origin rt (.inl rfl)
  exact ⟨_,_,(ray_balance p xx yy xy yx den cross).mpr ⟨live,td,ts⟩⟩

theorem ray_domain (x y : X) :
    (∃ s, RaySpread Q e x y s) ↔ (¬ Origin Q x) ∧ ¬ Origin Q y :=
  ⟨fun ⟨_,_,r⟩ => ray_live p r,fun h => ray_total p h.1 h.2⟩

theorem ray_range (anc : Anchor Q e) (c : Abelian Q e f) (g : RayReading Q e x y s t) :
    SquareValue Q e f s ∧ SquareValue Q e f t ∧ Plus Q e f t s e := by
  obtain ⟨_,_,_,_,_,_,xx,yy,xy,yx,ab,live,jl,td,ts⟩ := g
  have mul := p.incidence.projective_times p.moves
  have d := (mul _ _ _).mp ab
  have w := (mul _ _ _).mp jl
  have a := (p.incidence.projective_plus p.moves _ _ _).mp ts
  have v := (mul _ _ _).mp td
  have cent : NormsCentral Q e f := unit_central c
  have sd := square_product p cent (diagonal_square p anc xx) (diagonal_square p anc yy) d
  have st := square_remove p cent sd live (c v) ⟨_,_,pair_hermitian p xy yx,w⟩
  have le := gap_determinant p anc cent xx yy xy yx d w
  obtain ⟨_,ss,b⟩ := (norm_mul_iff p cent sd live (c v) (p.unit_right (product_axis d))).mp le
  exact ⟨(Seed.moves p.incidence p.moves).cancel p.origin b a ▸ ss,st,a⟩

theorem ray_perpendicular (g : RayReading Q e x y s t) :
    (s=e ↔ Origin Q t) ∧ (s=e ↔ Silent Q x y) := by
  have ny := (ray_live p g).2
  obtain ⟨_,_,_,_,_,_,xx,yy,xy,yx,ab,live,jl,td,ts⟩ := g
  have mul := p.incidence.projective_times p.moves
  have den := (mul _ _ _).mp ab
  have w := (mul _ _ _).mp jl
  have v := (mul _ _ _).mp td
  have a := (p.incidence.projective_plus p.moves _ _ _).mp ts
  have eq := norm_equal p ((Seed.moves p.incidence p.moves).commute p.origin a)
  refine ⟨eq,eq.trans (Iff.trans ?_ (silent_iff p ny).symm)⟩
  constructor
  · intro z
    obtain rfl := p.pin z
    have null := p.incidence.rays.single v (p.times_zero_left (product_axis den))
    rcases p.split xy.1 with hz|nz
    · exact p.pin hz ▸ xy
    exact False.elim (p.product_nonzero nz ((pair_hermitian p xy yx).live p nz) w
      (null.symm ▸ p.origin))
  intro z
  obtain rfl := pair_unique p xy z
  obtain rfl := p.incidence.rays.single w (p.times_zero_left yx.1)
  exact p.cancel_right live (p.times_zero_left (product_axis den)) v ▸ p.origin

#print axioms ray_total
#print axioms ray_domain
#print axioms ray_range
#print axioms ray_perpendicular
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
