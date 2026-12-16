import NativeNormSign

/-! The two consecutive self-adjoint scalars u and v with sum x satisfy
    u² + x = u² + u + v = uv + v = v². Only the spine is needed. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {Q : X → X → Prop}
variable {e f o x : X}

theorem norm_difference (p : Spine Q e f o) (hx : Adjoint Q e f x x) :
    ∃ a b, SquareValue Q e f a ∧ SquareValue Q e f b ∧ Plus Q e f a x b := by
  have m := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  have he := adjoint_unit p
  obtain ⟨j,ej⟩ := m.solve p.origin re hx.1
  have hj := norm_fixed_gap p he hx ej
  obtain ⟨_,two⟩ := m.sum_exists p.origin re re
  obtain ⟨u,ru,du,unique⟩ := p.divide_left two.1 (exterior_live p (unit_square p) two) hj.1
  have dbl := p.right_dist two (p.unit_left ru) (p.unit_left ru) du
  obtain ⟨_,ad⟩ := adjoint_exists p ru
  obtain ⟨_,dw⟩ := p.product two.1 ad.1
  have ww := p.right_dist two (p.unit_left ad.1) (p.unit_left ad.1) dw
  have eq := adjoint_unique p (ad.add p ad dbl ww) hj
  have hu : Adjoint Q e f u u := unique _ (eq ▸ dw) ▸ ad
  obtain ⟨v,ue⟩ := m.sum_exists p.origin ru re
  have hv := hu.add p he ue ue
  have sum := add_chain p dbl ue (m.commute p.origin ej)
  obtain ⟨_,uu⟩ := p.product ru ru
  obtain ⟨_,uv⟩ := p.product ru ue.1
  obtain ⟨_,vv⟩ := p.product ue.1 ue.1
  exact ⟨_,_,⟨_,_,hu,uu⟩,⟨_,_,hv,vv⟩,add_chain p
    (p.left_dist ue uu (p.unit_right ru) uv) sum (p.right_dist ue uv (p.unit_left ue.1) vv)⟩

#print axioms norm_difference
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
