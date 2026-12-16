import NativeFlowDistanceCross

/-! The code comparison is equivalent to a geometric strict bound.
A positive gap stays positive after clearing a positive denominator.
Conversely a positive ratio that draws an integer is a positive mark. -/
set_option genInjectivity false
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
open NativeIncidencePlane (Origin Radial Numeral Plus Times Difference Conjugate)
open PencilMoves (zero_axis product_axis)
open IntegerTerm (denominator)
variable {X : Type} {Q : X → X → Prop}
variable {e f i x y z a b c d j k u v w m t l r : X}
variable {C D : GaussianCode} {n : Nat} {A B : IntegerTerm}
variable (h : Three Q e f i)

def Inside (Q : X → X → Prop) (e f x y j : X) :=
  ∃ d a b r, Difference Q e f x y d ∧ NormGraph Q e f d a ∧
    Times Q e f a j b ∧ PositiveRatio Q e f r ∧ Plus Q e f b r e

include h

private theorem mark_ratio (g : PositiveMark Q e f x) : PositiveRatio Q e f x :=
  ⟨e,x,h.positive_unit,g,h.ground.2.moves.one_times g.axis⟩

private theorem literal_positive (lit : LiteralPoint Q e f x) (pos : PositiveRatio Q e f x) :
    PositiveMark Q e f x := by
  rcases h.signed_cases lit with zero|mark|⟨_,m,_,ho,add⟩
  · exact False.elim (h.ratio_nonzero pos zero)
  · exact mark
  · exact False.elim (h.ratio_nonzero (h.ratio_sum pos (mark_ratio h m) add) ho)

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
  apply (less_pair_iff h A B).trans
  apply (PairReading.positive h (PairReading.read h dz)).symm.trans
  constructor
  · exact fun mz => ⟨w,⟨v,z,mv,mz,vw⟩,add⟩
  · rintro ⟨_,pos,step⟩
    exact literal_positive h (Cross.literal h dz)
      (h.ratio_product (mark_ratio h mv) (p.cancel ho step add ▸ pos) vw)

theorem gap_iff (enc : PointEncoded Q e f i C x) (enc' : PointEncoded Q e f i D y)
    (number : Numeral Q e f n.succ j) (diff : Difference Q e f x y d)
    (norm : NormGraph Q e f d a) (scale : Times Q e f a j b) :
    PointNear Q e f C D n ↔ ∃ r, PositiveRatio Q e f r ∧ Plus Q e f b r e := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨u,v,du,dv,mv,mul⟩ := Cross.scaled h enc enc' diff norm
  obtain ⟨w,uj⟩ := p.product_exists r pr (product_axis mul) (numeral_radial number)
  obtain ⟨_,vb⟩ := p.product_exists r pr mv.axis (product_axis scale)
  have eq := p.mul_assoc r pr h.no_box mul scale uj vb
  obtain ⟨_,num,step⟩ := number
  have dw : IntegerTerm.Draw Q e f (.mul (Cross.squared C D) (.add (.nat n) .one)) w :=
    ⟨u,du,j,⟨_,num,e,rfl,step⟩,uj⟩
  exact scaled_less h dw dv mv (eq.symm ▸ vb)

theorem inside_iff (enc : PointEncoded Q e f i C x) (enc' : PointEncoded Q e f i D y)
    (number : Numeral Q e f n.succ j) :
    PointNear Q e f C D n ↔ Inside Q e f x y j := by
  constructor
  · intro near
    obtain ⟨_,p,r,pr,_⟩ := h.ground
    obtain ⟨_,ho⟩ := r.origin
    have ax {C : GaussianCode} {u : X} (g : PointEncoded Q e f i C u) : Radial Q e u := by
      obtain ⟨_,_,draw⟩ := g
      exact term_axis h draw
    obtain ⟨_,diff⟩ := p.solve ho (ax enc') (ax enc)
    obtain ⟨a,norm⟩ := norm_of_axis h ((p.vertical ho).mpr diff).axes.2.1
    have ra : Radial Q e a := by
      obtain ⟨_,_,m⟩ := norm
      exact product_axis m
    obtain ⟨_,scale⟩ := p.product_exists r pr ra (numeral_radial number)
    obtain ⟨_,g⟩ := (gap_iff h enc enc' number diff norm scale).mp near
    exact ⟨_,_,_,_,diff,norm,scale,g⟩
  · rintro ⟨_,_,_,_,diff,norm,scale,g⟩
    exact (gap_iff h enc enc' number diff norm scale).mpr ⟨_,g⟩

#print axioms Inside
#print axioms scaled_less
#print axioms gap_iff
#print axioms inside_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
