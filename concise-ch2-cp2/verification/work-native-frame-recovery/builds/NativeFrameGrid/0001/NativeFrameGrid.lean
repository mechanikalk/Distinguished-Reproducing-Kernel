import NativeFrameUnit

/-! A replacement auxiliary point changes just the second coordinate.
Its height factor is invertible. Representatives on a ray are obtained
from the actual multiplication witness, with no selector on points. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

namespace VerticalUnit
variable (h : Three Q e f i) (unit : VerticalUnit Q e f g o t s)
include h unit

theorem corner (ck : Corner Q e g k) : Grid Q e f e t k :=
  corner_labels h unit.zero unit.grid ck

theorem is_corner (gk : Grid Q e f e t k) : Corner Q e g k :=
  corner_of_labels h unit.zero unit.grid (unit.nonzero h) gk

theorem convert (gx : Grid Q e g a b x) : ∃ v, Grid Q e f a v x ∧ Times Q e f b t v := by
  obtain ⟨ra,rb,hx,k,w,ck,rw,sw,sx⟩ := gx
  obtain ⟨_,v,fx⟩ := h.ground.2.moves.grid.cover x
  obtain ⟨_,u,fw⟩ := h.ground.2.moves.grid.cover w
  obtain rfl := first_label h fx hx ra
  obtain rfl := first_label h fw sw rb
  obtain rfl := height_equal_all h unit.zero unit.grid fx fw sx
  exact ⟨_,fx,w,k,fw,unit.corner h ck,rw.elim (fun eq => .inl eq.symm)
    (fun no => .inr (fun ⟨_,a,b⟩ => no ⟨_,b,a⟩))⟩

theorem restore_grid (gx : Grid Q e f a v x) (mul : Times Q e f b t v) :
    Grid Q e g a b x := by
  obtain ⟨w,k,gw,gk,rad⟩ := mul
  exact ⟨gx.1,gw.1,gx.2.2.1,k,w,unit.is_corner h gk,
    rad.elim (fun eq => .inl eq.symm) (fun no => .inr (fun ⟨_,a,b⟩ => no ⟨_,b,a⟩)),
    gw.2.2.1,(height_test h unit.zero unit.grid (unit.nonzero h) gx gw).mpr rfl⟩

theorem coordinates :
    Grid Q e g a b x ↔ ∃ v, Grid Q e f a v x ∧ Times Q e f b t v :=
  ⟨unit.convert h,fun ⟨_,gx,m⟩ => unit.restore_grid h gx m⟩

theorem undo_height (mul : Times Q e f b t v) : Times Q e f v s b := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,z⟩ := p.product_exists r pr (product_axis mul) unit.star.2.1
  have rb : Radial Q e b := by obtain ⟨_,_,gb,_⟩ := mul; exact gb.1
  exact p.mul_assoc r pr h.no_box mul unit.unit z (p.times_one r rb) ▸ z

theorem from_base (gx : Grid Q e f a v x) :
    ∃ b, Grid Q e g a b x ∧ Times Q e f b t v := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨b,m⟩ := p.product_exists r pr gx.2.1 unit.star.2.1
  obtain ⟨_,z⟩ := p.product_exists r pr (product_axis m) unit.star.1
  have bt := p.mul_assoc r pr h.no_box m (h.drawing_comm unit.unit) z (p.times_one r gx.2.1)
  exact ⟨_,unit.restore_grid h gx (bt ▸ z),bt ▸ z⟩

theorem tilted_value (gx : Grid Q e g a b x) (ck : Corner Q e g k)
    (add : Plus Q e f a b u) : Pairing Q e f x k u := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,fx,m⟩ := unit.convert h gx
  exact ⟨_,_,_,_,_,_,_,_,fx,unit.corner h ck,p.conj_unit r,unit.star,
    p.times_one r gx.1,unit.undo_height h m,add⟩

#print axioms coordinates
#print axioms undo_height
#print axioms from_base
#print axioms tilted_value
end VerticalUnit
end Concise.NativeIncidenceDiagram.LocalBook.Profile
