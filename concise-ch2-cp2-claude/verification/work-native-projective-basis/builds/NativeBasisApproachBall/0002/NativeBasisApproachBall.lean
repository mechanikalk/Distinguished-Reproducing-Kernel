import NativeBasisEncode
import NativeBasisSound
import NativeBasisNear

/-! Positive rational radii are exactly the encoded positive points.
The same observation removes the code witness from each ball test. -/
set_option genInjectivity false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
open NativeIncidencePlane (Origin Numeral)
variable {X : Type} {Q : X → X → Prop}
variable {e f i x : X} {C : GaussianCode}
variable (h : Basic Q e f i)
include h

theorem positive_code (x : X) :
    Flow.Positive Q e x ↔ ∃ c, PointPositive Q e f c ∧ PointEncoded Q e f i c x := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,ci,_⟩ := h.imag_unit
  apply (h.positive_iff x).trans
  constructor
  · rintro ⟨d,a,⟨k,hd⟩,⟨l,ha⟩,m⟩
    obtain ⟨o,ho⟩ := r.origin
    have add := p.plus_zero (numeral_radial ha) ho
    exact ⟨⟨.ofNat l.succ,0,k⟩,⟨⟨o,ho,a,ha,l,a,ha,p.commute ho add⟩,o,ho,ho⟩,
      complete h ⟨a,o,d,o,a,ha,ho,hd,h.times_zero ci.1 ho,add,m⟩⟩
  · rintro ⟨c,⟨⟨_,ho,a,da,n,_,num,add⟩,j,dj,hj⟩,enc⟩
    have ma : PositiveMark Q e f a :=
      ⟨n,p.single ho (p.commute ho (p.plus_zero (numeral_radial num) ho)) add ▸ num⟩
    obtain ⟨_,_,d,_,_,ha,hb,hd,imag,sum,prod⟩ := sound h enc
    obtain rfl := h.int_single da ha
    obtain rfl := h.int_single dj hb
    obtain rfl := (p.full_rays r t).single imag (h.times_zero ci.1 hj)
    exact ⟨d,_,⟨_,hd⟩,ma,p.single ho sum (p.plus_zero ma.axis hj) ▸ prod⟩

theorem ball_iff (enc : PointEncoded Q e f i C x) (y z : X) :
    Flow.Ball Q e y z x ↔ (y=z ∨ PointWithin Q e f i y z C) := by
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨d,a,w,b,diff,na,nb,sum⟩
    exact ⟨d,a,w,b,x,(h.panel.minus_iff _ _ _).mp diff,(h.square_norm_iff _ _).mp na,
      (h.square_norm_iff _ _).mp nb,(h.panel.plus_iff _ _ _).mp sum,enc⟩
  · rintro ⟨d,a,w,b,_,diff,na,nb,sum,g⟩
    obtain rfl := view_single h (sound h g) (sound h enc)
    exact ⟨d,a,w,b,(h.panel.minus_iff _ _ _).mpr diff,(h.square_norm_iff _ _).mpr na,
      (h.square_norm_iff _ _).mpr nb,(h.panel.plus_iff _ _ _).mpr sum⟩

#print axioms positive_code
#print axioms ball_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
