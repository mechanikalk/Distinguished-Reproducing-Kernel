import NativeFrameArithmetic

/-! The height factor and its conjugate cancel between slots. This
fixes every pairing value, including values away from the finite plane. -/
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

theorem second_dual (dt : Times Q e f d t v)
    (cd : Conjugate Q e f d l) (cv : Conjugate Q e f v m) : Times Q e f t m l := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  have lm := (p.conj_times r cd unit.star cv).mp dt
  obtain ⟨_,tm⟩ := p.product_exists r pr unit.star.1 cv.2.1
  have eq := p.mul_assoc r pr h.no_box lm (h.drawing_comm unit.unit)
    (h.drawing_comm tm) (p.times_one r cd.2.1)
  exact eq ▸ tm

theorem second_product (bt : Times Q e f b t u) (dt : Times Q e f d t v)
    (cd : Conjugate Q e f d l) (cv : Conjugate Q e f v m)
    (prod : Times Q e f b l z) : Times Q e f u m z := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,result⟩ := p.product_exists r pr (product_axis bt) cv.2.1
  exact p.mul_assoc r pr h.no_box bt (unit.second_dual h dt cd cv) result prod ▸ result

theorem pairing_from (val : Pairing Q e g x y z) : Pairing Q e f x y z := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,_,_,_,_,_,_,_,gx,gy,cc,cd,ac,bd,sum⟩ := val
  obtain ⟨_,fx,bt⟩ := unit.convert h gx
  obtain ⟨_,fy,dt⟩ := unit.convert h gy
  obtain ⟨_,star⟩ := p.conjugate_exists r fy.2.1
  have ar := (unit.arithmetic h).symm
  exact ⟨_,_,_,_,_,_,_,_,fx,fy,(ar.star _ _).mp cc,star,(ar.times _ _ _).mp ac,
    unit.second_product h bt dt ((ar.star _ _).mp cd) star ((ar.times _ _ _).mp bd),
    (ar.plus _ _ _).mp sum⟩

theorem pairing_at (x y : X) : ∃ z, Pairing Q e g x y z := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  have ar := unit.arithmetic h
  obtain ⟨_,_,fx⟩ := p.grid.cover x
  obtain ⟨_,_,fy⟩ := p.grid.cover y
  obtain ⟨_,gx,_⟩ := unit.from_base h fx
  obtain ⟨_,gy,_⟩ := unit.from_base h fy
  obtain ⟨_,cc⟩ := p.conjugate_exists r gy.1
  obtain ⟨_,cd⟩ := p.conjugate_exists r gy.2.1
  obtain ⟨_,ac⟩ := p.product_exists r pr gx.1 cc.2.1
  obtain ⟨_,bd⟩ := p.product_exists r pr gx.2.1 cd.2.1
  obtain ⟨_,sum⟩ := p.sum_exists unit.zero (product_axis ac) (product_axis bd)
  exact ⟨_,_,_,_,_,_,_,_,_,gx,gy,(ar.star _ _).mp cc,(ar.star _ _).mp cd,
    (ar.times _ _ _).mp ac,(ar.times _ _ _).mp bd,(ar.plus _ _ _).mp sum⟩

theorem pairing_iff (x y z : X) : Pairing Q e f x y z ↔ Pairing Q e g x y z := by
  refine ⟨fun val => ?_,unit.pairing_from h⟩
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,other⟩ := unit.pairing_at h x y
  exact p.pairing_unique r pr (unit.pairing_from h other) val ▸ other

theorem agreement : FrameAgreement Q e f g :=
  ⟨unit.arithmetic h,unit.pairing_iff h⟩

end VerticalUnit

theorem auxiliary_agreement (h : Three Q e f i) (a : Auxiliary Q e g) :
    FrameAgreement Q e f g := by
  obtain ⟨_,_,_,unit⟩ := auxiliary_unit h a
  exact unit.agreement h

theorem agreement_of_three (h : Three Q e f i) (k : Three Q e g j) :
    FrameAgreement Q e f g :=
  auxiliary_agreement h (base_auxiliary k)

theorem auxiliary_unique (h : Three Q e f i) (ag : Auxiliary Q e g) (ak : Auxiliary Q e k) :
    FrameAgreement Q e g k :=
  (auxiliary_agreement h ag).symm.trans (auxiliary_agreement h ak)

#print axioms VerticalUnit.second_product
#print axioms auxiliary_agreement
#print axioms agreement_of_three
#print axioms auxiliary_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile
