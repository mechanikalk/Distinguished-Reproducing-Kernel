import NativeBasisNearCross

/-! The strict comparison in a code is the intrinsic nearness test.
Raw integer drawings are unique, so their comparison can be made
directly after clearing the positive denominator. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
open Seed
open NativeIncidencePlane (Origin Radial Numeral Plus Times Difference Opposite Conjugate)
open PencilMoves (zero_axis product_axis)
open IntegerTerm (denominator)
variable {X : Type} {Q : X → X → Prop}
variable {e f i x y z a b c d j k u v w m t l r o : X}
variable {C D : GaussianCode} {n : Nat} {A B : IntegerTerm}
variable (h : Basic Q e f i)
include h

namespace Basic

theorem literal_positive (lit : LiteralPoint Q e f x) (pos : PositiveRatio Q e f x) :
    PositiveMark Q e f x := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨d,a,md,ma,dx⟩ := pos
  rcases h.signed_cases lit with zero|mark|⟨y,my,o,ho,add⟩
  · exact False.elim ((p.factors_nonzero r pr dx (h.mark_nonzero ma)).2 zero)
  · exact mark
  · obtain ⟨_,dy⟩ := p.product_exists r pr md.axis my.axis
    have eq := p.left_dist r pr h.no_box add dx dy (h.times_zero md.axis ho)
    exact False.elim (h.mark_nonzero (h.mark_sum ma (h.mark_product md my dy) eq) ho)

theorem ratio_product (px : PositiveRatio Q e f x) (py : PositiveRatio Q e f y)
    (mul : Times Q e f x y z) : PositiveRatio Q e f z := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,_,ma,mu,ax⟩ := px
  obtain ⟨_,_,mb,mv,by'⟩ := py
  obtain ⟨_,ab⟩ := p.product_exists r pr ma.axis mb.axis
  obtain ⟨_,uv⟩ := p.product_exists r pr mu.axis mv.axis
  exact ⟨_,_,h.mark_product ma mb ab,h.mark_product mu mv uv,h.clear_product ax by' mul ab uv⟩

theorem square_norm_iff (x a : X) : Flow.SquareNorm Q e x a ↔ NormGraph Q e f x a :=
  exists_congr fun t => and_congr (h.panel.star_iff x t) (h.panel.times_iff t x a)

#print axioms literal_positive
#print axioms ratio_product
#print axioms square_norm_iff
end Basic

namespace NearProof

theorem scaled_less (du : IntegerTerm.Draw Q e f A u) (dv : IntegerTerm.Draw Q e f B v)
    (mv : PositiveMark Q e f v) (mul : Times Q e f v b u) :
    IntegerTerm.Less Q e f A B ↔ ∃ r, PositiveRatio Q e f r ∧ Plus Q e f b r e := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  have rb : Radial Q e b := by obtain ⟨_,_,_,g,_⟩ := mul; exact g.2.1
  obtain ⟨w,add⟩ := p.solve ho rb (.inl rfl)
  obtain ⟨z,vw⟩ := p.product_exists r pr mv.axis ((p.vertical ho).mpr add).axes.2.1
  have sum := p.left_dist r pr h.no_box add mul vw (p.times_one r mv.axis)
  have dz : IntegerTerm.Draw Q e f (.sub B A) z := ⟨v,dv,u,du,sum⟩
  constructor
  · rintro ⟨_,u',_,v',n,k,mk,step⟩
    obtain rfl := h.int_single u' du
    obtain rfl := h.int_single v' dv
    exact ⟨w,⟨_,z,mv,⟨n,p.cancel ho step sum ▸ mk⟩,vw⟩,add⟩
  · rintro ⟨_,pos,step⟩
    have pv : PositiveRatio Q e f v := ⟨e,v,h.positive_unit,mv,p.one_times mv.axis⟩
    obtain ⟨n,num⟩ := h.literal_positive (h.int_literal dz)
      (h.ratio_product pv (p.cancel ho step add ▸ pos) vw)
    exact ⟨u,du,v,dv,n,z,num,sum⟩

theorem gap_iff (enc : CodeView Q e f i C x) (enc' : CodeView Q e f i D y)
    (number : Numeral Q e f n.succ j) (diff : Difference Q e f x y d)
    (norm : NormGraph Q e f d a) (scale : Times Q e f a j b) :
    PointNear Q e f C D n ↔ ∃ r, PositiveRatio Q e f r ∧ Plus Q e f b r e := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨u,v,du,dv,mv,mul⟩ := scaled h enc enc' diff norm
  obtain ⟨w,uj⟩ := p.product_exists r pr (product_axis mul) (numeral_radial number)
  obtain ⟨_,vb⟩ := p.product_exists r pr mv.axis (product_axis scale)
  have eq := p.mul_assoc r pr h.no_box mul scale uj vb
  obtain ⟨_,num,step⟩ := number
  have dw : IntegerTerm.Draw Q e f (.mul (Flow.Cross.squared C D) (.add (.nat n) .one)) w :=
    ⟨u,du,j,⟨_,num,e,rfl,step⟩,uj⟩
  exact scaled_less h dw dv mv (eq.symm ▸ vb)

theorem inside_iff (enc : CodeView Q e f i C x) (enc' : CodeView Q e f i D y)
    (number : Numeral Q e f n.succ j) :
    PointNear Q e f C D n ↔ Flow.Inside Q e f x y j := by
  constructor
  · intro near
    obtain ⟨_,p,r,pr,_⟩ := h.ground
    obtain ⟨_,ho⟩ := r.origin
    have ax {C : GaussianCode} {u : X} (g : CodeView Q e f i C u) : Radial Q e u := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,g,_⟩ := g
      exact g.2.1
    obtain ⟨_,diff⟩ := p.solve ho (ax enc') (ax enc)
    obtain ⟨_,c⟩ := p.conjugate_exists r ((p.vertical ho).mpr diff).axes.2.1
    obtain ⟨a,v⟩ := p.product_exists r pr c.2.1 c.1
    have norm : NormGraph Q e f _ a := ⟨_,c,v⟩
    have ra : Radial Q e a := by
      obtain ⟨_,_,m⟩ := norm
      exact product_axis m
    obtain ⟨_,scale⟩ := p.product_exists r pr ra (numeral_radial number)
    obtain ⟨_,g⟩ := (gap_iff h enc enc' number diff norm scale).mp near
    exact ⟨_,_,_,_,diff,norm,scale,g⟩
  · rintro ⟨_,_,_,_,diff,norm,scale,g⟩
    exact (gap_iff h enc enc' number diff norm scale).mpr ⟨_,g⟩

#print axioms scaled_less
#print axioms gap_iff
#print axioms inside_iff
end NearProof

theorem view_near (u : CodeView Q e f i C x) (v : CodeView Q e f i D y)
    (num : Numeral Q e f n.succ j) : PointNear Q e f C D n ↔ Flow.Near Q e x y j :=
  (NearProof.inside_iff h u v num).trans (Iff.symm
    (exists_congr fun d => exists_congr fun a => exists_congr fun b => exists_congr fun r =>
      and_congr (h.panel.minus_iff x y d) (and_congr (h.square_norm_iff d a)
        (and_congr (h.panel.times_iff a j b)
          (and_congr (h.positive_iff r) (h.panel.plus_iff b r e))))))

#print axioms view_near
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
