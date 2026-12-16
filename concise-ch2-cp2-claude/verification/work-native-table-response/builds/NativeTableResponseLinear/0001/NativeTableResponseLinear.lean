import NativeTableResponseBase

/-! Reversing the four increments leaves both quadratic products
unchanged. Comparison of the linear terms gives a self-opposite
axis point, necessarily the origin by the corner argument. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
open NativeIncidencePlane (Plus Times)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d a' b' c' d' r s : X}

def Summand (Q : X → X → Prop) (e f a b c d : X) :=
  ∃ u v w j, Plus Q e f e a u ∧ Plus Q e f e d v ∧ Times Q e f u v w ∧
    Times Q e f b c j ∧ Plus Q e f j e w

theorem opposite_factors (p : Spine Q e f o) (ga : Plus Q e f a a' o)
    (gb : Plus Q e f b b' o) (ab : Times Q e f a b r) (ab' : Times Q e f a' b' s) : r=s := by
  have m := Seed.moves p.incidence p.moves
  have ra := (product_axes ab).1
  have rb := (product_axes ab').2
  obtain ⟨_,t⟩ := p.product ra rb
  exact m.cancel p.origin (m.commute p.origin (p.left_dist gb ab t (p.times_zero_right ra)))
    (p.right_dist ga t ab' (p.times_zero_left rb))

theorem summand_expand (p : Spine Q e f o) (h : Summand Q e f a b c d) :
    ∃ l r j, Plus Q e f a d l ∧ Times Q e f a d r ∧ Times Q e f b c j ∧ Plus Q e f l r j := by
  obtain ⟨_,_,_,j,ea,ed,uv,bc,hit⟩ := h
  have m := Seed.moves p.incidence p.moves
  have add := p.incidence.projective_plus p.moves
  have ra := ((add _ _ _).mpr ea).2.1
  have rd := ((add _ _ _).mpr ed).2.1
  obtain ⟨_,ad⟩ := p.product ra rd
  obtain ⟨_,ud⟩ := p.product ea.1 rd
  have dr := p.right_dist ea (p.unit_left rd) ad ud
  have total := p.left_dist ed (p.unit_right ea.1) ud uv
  obtain ⟨_,l⟩ := m.sum_exists p.origin ra rd
  obtain ⟨_,t⟩ := m.sum_exists p.origin ra dr.1
  have lt := p.plus_medial l (m.commute p.origin (m.plus_zero (product_axis ad) p.origin))
    (m.plus_zero ra p.origin) dr t
  have compare := p.plus_medial t (m.plus_zero (.inl rfl) p.origin) (m.commute p.origin ea)
    (m.plus_zero dr.1 p.origin) total
  have eq := m.cancel p.origin (m.commute p.origin compare) (m.commute p.origin hit)
  exact ⟨_,_,j,l,ad,bc,eq ▸ lt⟩

theorem linear (p : Spine Q e f o) (ga : Plus Q e f a a' o) (gb : Plus Q e f b b' o)
    (gc : Plus Q e f c c' o) (gd : Plus Q e f d d' o)
    (first : Summand Q e f a b c d) (second : Summand Q e f a' b' c' d') :
    Plus Q e f a d o := by
  have m := Seed.moves p.incidence p.moves
  obtain ⟨_,_,_,l,ad,bc,t⟩ := summand_expand p first
  obtain ⟨_,_,_,l',ad',bc',t'⟩ := summand_expand p second
  obtain rfl := opposite_factors p ga gd ad ad'
  obtain rfl := opposite_factors p gb gc bc bc'
  obtain rfl := m.cancel p.origin (m.commute p.origin t) (m.commute p.origin t')
  have self := p.plus_medial l l' ga gd (m.plus_zero (zero_axis p.origin) p.origin)
  exact p.pin (p.double_zero ⟨o,p.origin,self⟩) ▸ l

#print axioms Summand
#print axioms opposite_factors
#print axioms summand_expand
#print axioms linear
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
