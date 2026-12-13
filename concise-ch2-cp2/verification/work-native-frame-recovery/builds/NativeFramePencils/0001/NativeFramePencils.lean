import NativeFramePairing

/-! The auxiliary coordinate change carries point addition and scaling
through the same height factor. Swapping both pairs of coordinates
reverses the two summands of the pairing. Thus every swap preserves
incidence, including the restricted swaps in the pencil tests. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid AddPoint Pairing)
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f g i o t s a b c d x y u v : X}

namespace VerticalUnit
variable (h : Three Q e f i) (unit : VerticalUnit Q e f g o t s)
include h unit

theorem add_point_iff (x y z : X) :
    AddPoint Q e f x y z ↔ AddPoint Q e g x y z := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  constructor
  · rintro ⟨_,_,_,_,_,_,gx,gy,first,second,gz⟩
    obtain ⟨_,nx,bt⟩ := unit.from_base h gx
    obtain ⟨_,ny,dt⟩ := unit.from_base h gy
    obtain ⟨_,nz,vt⟩ := unit.from_base h gz
    have add := p.right_dist r pr h.no_box second (unit.undo_height h bt)
      (unit.undo_height h dt) (unit.undo_height h vt)
    exact ⟨_,_,_,_,_,_,nx,ny,(unit.plus_iff h _ _ _).mp first,
      (unit.plus_iff h _ _ _).mp add,nz⟩
  · rintro ⟨_,_,_,_,_,_,gx,gy,first,second,gz⟩
    obtain ⟨_,fx,bt⟩ := unit.convert h gx
    obtain ⟨_,fy,dt⟩ := unit.convert h gy
    obtain ⟨_,fz,vt⟩ := unit.convert h gz
    have add := p.right_dist r pr h.no_box ((unit.plus_iff h _ _ _).mpr second) bt dt vt
    exact ⟨_,_,_,_,_,_,fx,fy,(unit.plus_iff h _ _ _).mpr first,add,fz⟩

theorem scale_iff (a x y : X) :
    Scale Q e f a x y ↔ Scale Q e g a x y := by
  constructor
  · rintro ⟨ra,_,_,_,_,gx,first,second,gy⟩
    obtain ⟨_,nx,bt⟩ := unit.from_base h gx
    obtain ⟨_,ny,dt⟩ := unit.from_base h gy
    have mul := (unit.scaled_product h ra bt dt).mpr second
    exact ⟨ra,_,_,_,_,nx,(unit.times_iff h _ _ _).mp first,
      (unit.times_iff h _ _ _).mp mul,ny⟩
  · rintro ⟨ra,_,_,_,_,gx,first,second,gy⟩
    obtain ⟨_,fx,bt⟩ := unit.convert h gx
    obtain ⟨_,fy,dt⟩ := unit.convert h gy
    have mul := (unit.scaled_product h ra bt dt).mp ((unit.times_iff h _ _ _).mpr second)
    exact ⟨ra,_,_,_,_,fx,(unit.times_iff h _ _ _).mpr first,mul,fy⟩

theorem swap_value (gx : Grid Q e g a b x) (gy : Grid Q e g c d y)
    (gu : Grid Q e g b a u) (gv : Grid Q e g d c v) :
    ∃ z, Pairing Q e f x y z ∧ Pairing Q e f u v z := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  have ar := unit.arithmetic h
  obtain ⟨_,cc⟩ := p.conjugate_exists r gy.1
  obtain ⟨_,cd⟩ := p.conjugate_exists r gy.2.1
  obtain ⟨_,ac⟩ := p.product_exists r pr gx.1 cc.2.1
  obtain ⟨_,bd⟩ := p.product_exists r pr gx.2.1 cd.2.1
  obtain ⟨z,add⟩ := p.sum_exists unit.zero (product_axis ac) (product_axis bd)
  have left : Pairing Q e g x y z :=
    ⟨_,_,_,_,_,_,_,_,gx,gy,(ar.star _ _).mp cc,(ar.star _ _).mp cd,
      (ar.times _ _ _).mp ac,(ar.times _ _ _).mp bd,(ar.plus _ _ _).mp add⟩
  have right : Pairing Q e g u v z :=
    ⟨_,_,_,_,_,_,_,_,gu,gv,(ar.star _ _).mp cd,(ar.star _ _).mp cc,
      (ar.times _ _ _).mp bd,(ar.times _ _ _).mp ac,(ar.plus _ _ _).mp (p.commute unit.zero add)⟩
  exact ⟨z,unit.pairing_from h left,unit.pairing_from h right⟩

theorem swap_iff (gx : Grid Q e g a b x) (gy : Grid Q e g c d y)
    (gu : Grid Q e g b a u) (gv : Grid Q e g d c v) : Q x y ↔ Q u v := by
  obtain ⟨_,left,right⟩ := unit.swap_value h gx gy gu gv
  exact (h.edge_pairing left).trans (h.edge_pairing right).symm

theorem pencils : LeanPencils Q e g := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  refine ⟨?_,?_,p.grid.reverse,?_,?_⟩
  · intro x
    obtain ⟨_,_,gx⟩ := p.grid.cover x
    obtain ⟨_,nx,_⟩ := unit.from_base h gx
    exact ⟨_,_,nx⟩
  · intro a w x hw gx
    obtain ⟨_,fx,wt⟩ := unit.convert h gx
    have zero := (h.drawing_arithmetic.identities w t hw unit.star.1).2.2
    have eq := (p.full_rays r pr).single wt (h.drawing_comm zero)
    exact p.grid.strip a w x hw (eq ▸ fx)
  · exact fun _ _ _ _ _ _ _ _ gx gy gu gv _ => (unit.swap_iff h gx gy gu gv).mp
  · intro y x z w u v a rad xy zy add scale move
    exact p.grid.lines y x z w u v a rad xy zy
      ((unit.add_point_iff h _ _ _).mpr add) ((unit.scale_iff h _ _ _).mpr scale)
      ((unit.add_point_iff h _ _ _).mpr move)

#print axioms add_point_iff
#print axioms scale_iff
#print axioms swap_value
#print axioms swap_iff
#print axioms pencils
end VerticalUnit

theorem auxiliary_add_point (h : Three Q e f i) (aux : Auxiliary Q e g) (x y z : X) :
    AddPoint Q e f x y z ↔ AddPoint Q e g x y z := by
  obtain ⟨_,_,_,unit⟩ := auxiliary_unit h aux
  exact unit.add_point_iff h x y z

theorem auxiliary_scale (h : Three Q e f i) (aux : Auxiliary Q e g) (a x y : X) :
    Scale Q e f a x y ↔ Scale Q e g a x y := by
  obtain ⟨_,_,_,unit⟩ := auxiliary_unit h aux
  exact unit.scale_iff h a x y

theorem auxiliary_pencils (h : Three Q e f i) (a : Auxiliary Q e g) : LeanPencils Q e g := by
  obtain ⟨_,_,_,unit⟩ := auxiliary_unit h a
  exact unit.pencils h

#print axioms auxiliary_add_point
#print axioms auxiliary_scale
#print axioms auxiliary_pencils
end Concise.NativeIncidenceDiagram.LocalBook.Profile
