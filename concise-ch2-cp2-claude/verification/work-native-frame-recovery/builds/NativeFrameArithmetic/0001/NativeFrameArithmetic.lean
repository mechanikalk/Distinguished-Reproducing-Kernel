import NativeFrameGrid
import NativeFrameLaws

/-! Changing the second direction scales both heights of the product
diagram by the same nonzero factor. The conjugate factor in a corner
comparison exactly undoes that scale in the addition diagram. -/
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

theorem tilted_grid (ra : Radial Q e a) (rb : Radial Q e b) :
    ∃ x, Grid Q e g a b x := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,m⟩ := p.product_exists r pr rb unit.star.1
  obtain ⟨x,gx⟩ := p.make _ _ ra (product_axis m)
  exact ⟨x,unit.restore_grid h gx m⟩

theorem tilted_add (gx : Grid Q e g a b x) (ck : Corner Q e g k)
    (rc : Radial Q e c) : Same Q k x c ↔ Plus Q e f a b c := by
  obtain ⟨_,p,_,_,_⟩ := h.ground
  have gc := axis_corner_value h unit.zero (unit.corner h ck) unit.star rc
  constructor
  · intro same
    obtain ⟨u,add⟩ := p.sum_exists unit.zero gx.1 gx.2.1
    exact probe_equal h (unit.corner h ck) same (unit.tilted_value h gx ck add) gc ▸ add
  · intro add
    exact same_of_probe h (unit.corner h ck) (unit.tilted_value h gx ck add) gc

theorem plus_iff (a b c : X) : Plus Q e f a b c ↔ Plus Q e g a b c := by
  constructor
  · intro add
    obtain ⟨_,p,_,_,_⟩ := h.ground
    obtain ⟨_,_,_,gx,_⟩ := id add
    obtain ⟨x,u⟩ := unit.tilted_grid h gx.1 gx.2.1
    obtain ⟨k,v⟩ := p.make _ _ (.inl rfl) unit.star.1
    have ck := unit.is_corner h v
    exact ⟨add.1,x,k,u,ck,(unit.tilted_add h u ck add.1).mpr add⟩
  · rintro ⟨rc,_,_,gx,k,same⟩
    exact (unit.tilted_add h gx k rc).mp same

theorem scaled_product (ra : Radial Q e a) (bt : Times Q e f b t u) (ct : Times Q e f c t v) :
    Times Q e f a b c ↔ Times Q e f a u v := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  constructor
  · intro ab
    obtain ⟨_,au⟩ := p.product_exists r pr ra (product_axis bt)
    exact (p.mul_assoc r pr h.no_box ab bt ct au).symm ▸ au
  · intro au
    have rb : Radial Q e b := by obtain ⟨_,_,gb,_⟩ := bt; exact gb.1
    obtain ⟨_,ab⟩ := p.product_exists r pr ra rb
    obtain ⟨_,dt⟩ := p.product_exists r pr (product_axis ab) unit.star.1
    have equal := p.mul_assoc r pr h.no_box ab bt dt au
    exact p.right_cancel r pr h.no_box (unit.nonzero h) (equal ▸ dt) ct ▸ ab

theorem times_iff (a b c : X) : Times Q e f a b c ↔ Times Q e g a b c := by
  constructor
  · intro ab
    obtain ⟨_,p,r,pr,_⟩ := h.ground
    obtain ⟨_,_,x,y,_⟩ := id ab
    obtain ⟨_,bt⟩ := p.product_exists r pr y.2.1 unit.star.1
    obtain ⟨_,ct⟩ := p.product_exists r pr x.2.1 unit.star.1
    obtain ⟨u,v,gu,gv,rad⟩ := (unit.scaled_product h x.1 bt ct).mp ab
    exact ⟨u,v,unit.restore_grid h gu ct,unit.restore_grid h gv bt,rad⟩
  · rintro ⟨x,y,gx,gy,rad⟩
    obtain ⟨_,u,ct⟩ := unit.convert h gx
    obtain ⟨_,v,bt⟩ := unit.convert h gy
    exact (unit.scaled_product h gx.1 bt ct).mpr ⟨x,y,u,v,rad⟩

theorem arithmetic : ScalarAgreement Q e f g :=
  ⟨unit.plus_iff h,unit.times_iff h⟩

#print axioms tilted_add
#print axioms scaled_product
#print axioms arithmetic
end VerticalUnit

theorem auxiliary_arithmetic (h : Three Q e f i) (a : Auxiliary Q e g) : ScalarAgreement Q e f g := by
  obtain ⟨_,_,_,unit⟩ := auxiliary_unit h a
  exact unit.arithmetic h

#print axioms auxiliary_arithmetic
end Concise.NativeIncidenceDiagram.LocalBook.Profile
