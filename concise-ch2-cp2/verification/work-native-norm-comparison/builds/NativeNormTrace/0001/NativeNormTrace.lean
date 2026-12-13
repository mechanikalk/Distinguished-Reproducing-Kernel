import NativeUnitBook

/-! A squared error at most half the unit forces a live trace.
    For u + w = 1 the two distributive laws give N(w) + (u + u*) = 1 + N(u). -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)
open PencilMoves (product_axis)

variable {X : Type} {Q : X → X → Prop}
variable {e f o x y u v a r z w n : X}

theorem norm_sum_live (p : Spine Q e f o) (sx : SquareValue Q e f x)
    (sy : SquareValue Q e f y) (lx : ¬ Origin Q x) (add : Plus Q e f x y r) :
    ¬ Origin Q r := by
  obtain ⟨_,_,hx,mx⟩ := sx
  obtain ⟨_,_,hy,my⟩ := sy
  intro h
  obtain rfl := p.pin (anisotropic p hx hy mx my add h).1
  exact lx (p.incidence.rays.single (p.times_zero_left hx.1) mx ▸ p.origin)

theorem norm_trace (p : Spine Q e f o) (anc : Anchor Q e)
    (hu : Adjoint Q e f u v) (hw : Adjoint Q e f w z)
    (comp : Plus Q e f u w e) (sq : Times Q e f w z n)
    (below : NormBelow Q e f n a) (sa : SquareValue Q e f a)
    (la : ¬ Origin Q a) (half : Plus Q e f a a e) :
    ∃ r, Plus Q e f u v r ∧ SquareValue Q e f r ∧ ¬ Origin Q r := by
  have m := Seed.moves p.incidence p.moves
  obtain ⟨_,vz⟩ := m.sum_exists p.origin hu.1 hw.1
  have dual : Plus Q e f v z e :=
    adjoint_unique p (hu.add p hw comp vz) (adjoint_unit p) ▸ vz
  obtain ⟨j,uv⟩ := p.product hu.radial hu.1
  obtain ⟨_,uz⟩ := p.product hu.radial hw.1
  have sj : SquareValue Q e f j := ⟨_,_,hu,uv⟩
  have ju := p.left_dist dual uv uz (p.unit_right hu.radial)
  have lz := p.right_dist comp uz sq (p.unit_left hw.1)
  obtain ⟨_,un⟩ := m.sum_exists p.origin hu.radial (product_axis sq)
  have zj := m.commute p.origin (add_chain p ju lz un)
  obtain ⟨_,ej⟩ := m.sum_exists p.origin dual.1 (product_axis uv)
  have sum := add_chain p dual zj ej
  obtain ⟨r,vu⟩ := m.sum_exists p.origin hu.1 hu.radial
  obtain ⟨_,rn⟩ := m.sum_exists p.origin vu.1 (product_axis sq)
  have nr := m.commute p.origin (p.plus_assoc vu un rn sum ▸ rn)
  obtain ⟨_,sh,nh⟩ := below
  obtain ⟨_,ha⟩ := m.sum_exists p.origin
    ((p.incidence.projective_plus p.moves _ _ _).mpr nh).2.1 nh.1
  have nd := add_chain p nh ha half
  have sd := square_sum p anc sh sa ha
  have ld := norm_sum_live p sa sh la (m.commute p.origin ha)
  obtain ⟨_,dj⟩ := m.sum_exists p.origin ha.1 (product_axis uv)
  have dr := m.cancel p.origin (add_chain p nd dj ej) nr ▸ dj
  exact ⟨r,m.commute p.origin vu,square_sum p anc sd sj dr,norm_sum_live p sd sj ld dr⟩

#print axioms norm_sum_live
#print axioms norm_trace
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
