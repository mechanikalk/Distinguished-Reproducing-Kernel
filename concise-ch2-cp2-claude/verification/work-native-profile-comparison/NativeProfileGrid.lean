import NativeProfileBridge

/-! Incidence alone transports the scalar diagrams across a bridge.
Choose each radial witness with its pole already fixed. This also
applies to the auxiliary grids in multiplication, in reverse order. -/
set_option genInjectivity false
set_option maxHeartbeats 1800000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Same Corner Grid Plus Times Opposite Conjugate)
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop} {G : X → Y → Prop}
variable {e f u v x y z : X} {a b r s p q : Y}

namespace Bridge
variable (d : Bridge Q R G)
include d

theorem same (ge : G e a) (gx : G x p) (gy : G y q) (op : Same Q e x y) :
    Same R a p q := by
  intro t ht
  obtain ⟨_,gt⟩ := d.flip.ray ge ht
  exact (d.edge gx gt.1).symm.trans ((op _ gt.2.2).trans (d.edge gy gt.1))

theorem corner (ge : G e a) (gf : G f b) (gx : G x p) (op : Corner Q e f x) :
    Corner R a b p :=
  ⟨d.same ge ge gx op.1,d.same gf gf gx op.2⟩

theorem grid (ge : G e a) (gf : G f b) (gu : Axial Q e R a G u r)
    (gv : Axial Q e R a G v s) (gx : G x p) (g : Grid Q e f u v x) :
    Grid R a b r s p := by
  obtain ⟨_,_,ux,t,_,corner,ray,vw,xw⟩ := g
  obtain ⟨_,gt⟩ := d.left t
  obtain ⟨_,gw⟩ := d.ray gt ray
  exact ⟨gu.2.2,gv.2.2,d.same ge gu.1 gx ux,_,_,d.corner ge gf gt corner,gw.2.2,
    d.same ge gv.1 gw.1 vw,d.same gf gx gw.1 xw⟩

theorem plus (ge : G e a) (gf : G f b) (gx : Axial Q e R a G x p)
    (gy : Axial Q e R a G y q) (gz : Axial Q e R a G z r) (op : Plus Q e f x y z) :
    Plus R a b p q r := by
  obtain ⟨_,u,v,g,c,h⟩ := op
  obtain ⟨_,gu⟩ := d.left u
  obtain ⟨_,gv⟩ := d.left v
  exact ⟨gz.2.2,_,_,d.grid ge gf gx gy gu g,d.corner ge gf gv c,d.same gv gu gz.1 h⟩

theorem times (ge : G e a) (gf : G f b) (gx : Axial Q e R a G x p)
    (gy : Axial Q e R a G y q) (gz : Axial Q e R a G z r) (op : Times Q e f x y z) :
    Times R a b p q r := by
  obtain ⟨_,v,m,n,h⟩ := op
  obtain ⟨_,gv⟩ := d.left v
  obtain ⟨_,gu⟩ := d.ray gv h
  exact ⟨_,_,d.grid ge gf gx gz gu.1 m,d.grid ge gf ⟨ge,.inl rfl,.inl rfl⟩ gy gv n,gu.2.2⟩

theorem opposite (ge : G e a) (gf : G f b) (gx : Axial Q e R a G x p)
    (gy : Axial Q e R a G y q) (op : Opposite Q e f x y) : Opposite R a b p q := by
  obtain ⟨_,ho,h⟩ := op
  obtain ⟨_,go⟩ := d.ray ge h.1
  exact ⟨_,(d.origin go.1).mp ho,d.plus ge gf gx gy go h⟩

theorem opposite_product (ge : G e a) (gf : G f b) (gx : Axial Q e R a G x p)
    (gy : Axial Q e R a G y q) (op : ∃ z, Times Q e f x y z ∧ Opposite Q e f e z) :
    ∃ r, Times R a b p q r ∧ Opposite R a b a r := by
  obtain ⟨_,t,o⟩ := op
  obtain ⟨_,gz⟩ := d.ray ge (PencilMoves.product_axis t)
  exact ⟨_,d.times ge gf gx gy gz t,d.opposite ge gf ⟨ge,.inl rfl,.inl rfl⟩ gz o⟩

theorem conjugate (ge : G e a) (gf : G f b) (gx : Axial Q e R a G x p)
    (gy : Axial Q e R a G y q) (op : Conjugate Q e f x y) : Conjugate R a b p q := by
  refine ⟨gx.2.2,gy.2.2,fun w hw => ?_⟩
  obtain ⟨t,gt⟩ := d.flip.ray ge hw
  have test := op.2.2 t gt.2.2
  exact (d.edge gt.1 gx.1).symm.trans (test.trans
    ⟨d.opposite_product ge gf gt.flip gy,d.flip.opposite_product ge gf gt gy.flip⟩)

#print axioms same
#print axioms corner
#print axioms grid
#print axioms plus
#print axioms times
#print axioms opposite
#print axioms opposite_product
#print axioms conjugate
end Bridge
end Concise.NativeIncidenceDiagram.LocalBook.Profile
