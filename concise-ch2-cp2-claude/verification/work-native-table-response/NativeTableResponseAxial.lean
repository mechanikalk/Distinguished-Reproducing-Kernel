import NativeTableResponseBase

/-! At zero pairing the last scale of the tangent is the identity. An axial pole fixes the second marked direction, and the first image has unit first coordinate. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Grid Same Corner Plus Times Opposite Conjugate AddPoint)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o x y z w a b c d r s u v l t j k : X}

variable (p : Spine Q e f o)
include p

theorem zero_tangent_grid (g : Projective.pairing Q e x y o)
    (gx : Grid Q e f a b x) (gu : Grid Q e f c d u)
    (q : Projective.pairing Q e u y k) (ka : Times Q e f k a l) (kb : Times Q e f k b t)
    (cl : Plus Q e f c l r) (dt : Plus Q e f d t s) :
    Tangent Q e x y u v ↔ Grid Q e f r s v := by
  have m := Seed.moves p.incidence p.moves
  have sc := p.incidence.projective_scale p.moves
  have re : Radial Q e e := .inl rfl
  constructor
  · rintro ⟨_,q',w,sw,j,⟨_,h,sum⟩,_,⟨_,g',step⟩,sj⟩
    obtain rfl := pair_unique p q' q
    obtain rfl := pair_unique p g' g
    obtain rfl := m.single p.origin ((p.incidence.projective_plus p.moves _ _ _).mp step)
      (m.plus_zero re p.origin)
    obtain ⟨_,_,_,_,_,gx',kl,kt,gw⟩ := (sc _ _ _).mp sw
    obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gx' gx (fun _ => Iff.rfl)
    obtain rfl := p.incidence.rays.single kl ka
    obtain rfl := p.incidence.rays.single kt kb
    obtain ⟨_,_,_,_,_,gj,xm,ym,gv⟩ := (sc _ _ _).mp sj
    obtain ⟨cx,dy⟩ := p.incidence.sum_coords p.moves h gu gw gj sum
    have ex := (p.incidence.rays.single xm (p.unit_left gj.1)).trans (m.single p.origin cx cl)
    have ey := (p.incidence.rays.single ym (p.unit_left gj.2.1)).trans (m.single p.origin dy dt)
    exact ex ▸ ey ▸ gv
  · intro gv
    obtain ⟨w,gw⟩ := p.incidence.make p.moves (product_axis ka) (product_axis kb)
    have add : AddPoint Q e f u w v := ⟨_,_,_,_,_,_,gu,gw,cl,dt,gv⟩
    have form : Projective.form Q e true x y e :=
      ⟨o,g,(p.incidence.projective_plus p.moves _ _ _).mpr (m.plus_zero re p.origin)⟩
    exact ⟨k,q,w,(sc _ _ _).mpr ⟨q.1,_,_,_,_,gx,ka,kb,gw⟩,
      v,(p.incidence.intrinsic_sum p.moves _ _ _).mp add,
      e,form,⟨re,Eq,v,identity_dilation Q,rfl,rfl,fun _ => Iff.rfl⟩⟩

theorem axial_images (ry : Radial Q e y) (g : Projective.pairing Q e x y o) :
    ∃ t, Radial Q e t ∧ (∀ u, Tangent Q e x y e u ↔ Grid Q e f e t u) ∧
      ∀ v, Tangent Q e x y f v ↔ Grid Q e f o e v := by
  have m := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  have ro : Radial Q e o := zero_axis p.origin
  have oo := m.plus_zero ro p.origin
  have eo := m.plus_zero re p.origin
  obtain ⟨a,b,gx⟩ := p.cover x
  obtain ⟨r,ar⟩ := adjoint_exists p ry
  have gy := p.row_zero ry
  have ge := p.row_zero re
  have gf := p.incidence.mark p.origin
  have ao := adjoint_zero p
  have pe := pair_grid p ge gy ar ao (p.unit_left ar.1)
    (p.times_zero_right ro) (m.plus_zero ar.1 p.origin)
  have pf := pair_grid p gf gy ar ao (p.times_zero_left ar.1) (p.times_zero_right re) oo
  have ra : Times Q e f r a o := by
    rcases p.split ar.1 with hr|nr
    · exact (p.pin hr).symm ▸ p.times_zero_left gx.1
    obtain ⟨_,pr⟩ := p.product gx.1 ar.1
    have zero := pair_unique p (pair_grid p gx gy ar ao pr (p.times_zero_right gx.2.1)
      (m.plus_zero (product_axis pr) p.origin)) g
    have eq := p.cancel_right nr (zero ▸ pr) (p.times_zero_left ar.1)
    exact eq.symm ▸ p.times_zero_right ar.1
  obtain ⟨t,rb⟩ := p.product ar.1 gx.2.1
  have ot := m.commute p.origin (m.plus_zero (product_axis rb) p.origin)
  exact ⟨t,product_axis rb,fun _ => zero_tangent_grid p g gx ge pe ra rb eo ot,
    fun _ => zero_tangent_grid p g gx gf pf (p.times_zero_left gx.1)
      (p.times_zero_left gx.2.1) oo eo⟩

theorem axial_response_iff (ry : Radial Q e y) (g : Projective.pairing Q e x y o) :
    Response Q e f x y e f z ↔ z=e := by
  have m := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  obtain ⟨t,rt,first,second⟩ := axial_images p ry g
  have diff := m.commute p.origin (m.plus_zero re p.origin)
  have area {u v j} (gu : Grid Q e f e t u) (gv : Grid Q e f o e v) :=
    area_by_columns p gu gv (p.unit_left re) (p.times_zero_right rt) j
  constructor
  · intro h
    obtain ⟨u,gu⟩ := p.incidence.make p.moves re rt
    have gf := p.incidence.mark p.origin
    exact h u f e ((first u).mpr gu) ((second f).mpr gf) ((area gu gf).mpr diff)
  · intro eq u v c hu hv a
    exact eq.trans (m.cancel p.origin diff ((area ((first u).mp hu) ((second v).mp hv)).mp a))

theorem axial_response (_a : Anchor Q e) (ry : Radial Q e y)
    (g : Projective.pairing Q e x y o) (h : Response Q e f x y e f z) : z=e :=
  (axial_response_iff p ry g).mp h

#print axioms zero_tangent_grid
#print axioms axial_images
#print axioms axial_response_iff
#print axioms axial_response
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
