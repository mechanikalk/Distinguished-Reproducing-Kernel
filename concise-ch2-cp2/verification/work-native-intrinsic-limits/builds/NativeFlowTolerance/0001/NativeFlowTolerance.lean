import NativeFlowDistance

/-! Tolerances read directly from pointed incidence. A rapid comparison
uses a strictly positive rational remainder. Convergence permits a
norm remainder or equality, as in the pointwise limit test. -/
set_option genInjectivity false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
open NativeIncidencePlane (Origin Numeral)
open Projective (Mark plus minus times star)
variable {X : Type} {Q : X → X → Prop}
variable {e f i x y j : X} {C D : GaussianCode} {n : Nat}

def Positive (Q : X → X → Prop) (e r : X) :=
  ∃ d a, (Mark Q e d ∧ ¬ Origin Q d) ∧ (Mark Q e a ∧ ¬ Origin Q a) ∧ times Q e d r a

def SquareNorm (Q : X → X → Prop) (e x a : X) :=
  ∃ t, star Q e x t ∧ times Q e t x a

def Ball (Q : X → X → Prop) (e x y r : X) :=
  x=y ∨ ∃ d a w b, minus Q e x y d ∧ SquareNorm Q e d a ∧
    SquareNorm Q e w b ∧ plus Q e a b r

def Near (Q : X → X → Prop) (e x y j : X) :=
  ∃ d a b r, minus Q e x y d ∧ SquareNorm Q e d a ∧
    times Q e a j b ∧ Positive Q e r ∧ plus Q e b r e

variable (h : Three Q e f i)
include h

theorem positive_mark_iff (x : X) : (Mark Q e x ∧ ¬ Origin Q x) ↔ PositiveMark Q e f x := by
  constructor
  · rintro ⟨m,nz⟩
    have num : ∃ k, Numeral Q e f k x := by
      apply m (fun y => ∃ k, Numeral Q e f k y) (fun _ g => ⟨0,g⟩)
      rintro _ _ ⟨k,g⟩ s
      exact ⟨k.succ,_,g,(projective_plus h _ _ _).mp s⟩
    obtain ⟨k,g⟩ := num
    cases k with
    | zero => exact False.elim (nz g)
    | succ l => exact ⟨l,g⟩
  · rintro ⟨k,g⟩
    exact ⟨Seed.numeral_mark h g,h.mark_nonzero ⟨k,g⟩⟩

theorem positive_iff (x : X) : Positive Q e x ↔ PositiveRatio Q e f x :=
  exists_congr fun d => exists_congr fun a => and_congr (positive_mark_iff h d)
    (and_congr (positive_mark_iff h a) (projective_times h d x a))

theorem positive_code (x : X) :
    Positive Q e x ↔ ∃ c, PointPositive Q e f c ∧ PointEncoded Q e f i c x := by
  apply (positive_iff h x).trans
  constructor
  · rintro ⟨d,a,⟨k,hd⟩,⟨l,ha⟩,m⟩
    obtain ⟨_,p,r,_,_⟩ := h.ground
    obtain ⟨o,ho⟩ := r.origin
    have add := p.plus_zero (numeral_radial ha) ho
    exact ⟨⟨.ofNat l.succ,0,k⟩,⟨⟨o,ho,a,ha,l,a,ha,p.commute ho add⟩,o,ho,ho⟩,
      encode_multiplied h (a:=a) (b:=o) ha ho hd
        (CodeDraw.times_zero h (term_axis h (t:=.imag) rfl) ho) add m⟩
  · rintro ⟨_,pos,enc⟩
    obtain ⟨_,draw,ratio,_⟩ := Seed.code_ratio h pos
    exact h.code_unique draw enc ▸ ratio

theorem square_norm_iff (x a : X) : SquareNorm Q e x a ↔ NormGraph Q e f x a :=
  exists_congr fun t => and_congr (Projective.star_iff h x t) (projective_times h t x a)

theorem ball_iff (enc : PointEncoded Q e f i C x) (y z : X) :
    Ball Q e y z x ↔ (y=z ∨ PointWithin Q e f i y z C) := by
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨d,a,w,b,diff,na,nb,sum⟩
    exact ⟨d,a,w,b,x,(Projective.minus_iff h _ _ _).mp diff,(square_norm_iff h _ _).mp na,
      (square_norm_iff h _ _).mp nb,(projective_plus h _ _ _).mp sum,enc⟩
  · rintro ⟨d,a,w,b,_,diff,na,nb,sum,g⟩
    exact ⟨d,a,w,b,(Projective.minus_iff h _ _ _).mpr diff,(square_norm_iff h _ _).mpr na,
      (square_norm_iff h _ _).mpr nb,(projective_plus h _ _ _).mpr (h.code_unique g enc ▸ sum)⟩

theorem near_iff (enc : PointEncoded Q e f i C x) (enc' : PointEncoded Q e f i D y)
    (number : Numeral Q e f n.succ j) : PointNear Q e f C D n ↔ Near Q e x y j :=
  (inside_iff h enc enc' number).trans (Iff.symm
    (exists_congr fun d => exists_congr fun a => exists_congr fun b => exists_congr fun r =>
      and_congr (Projective.minus_iff h x y d) (and_congr (square_norm_iff h d a)
        (and_congr (projective_times h a j b)
          (and_congr (positive_iff h r) (projective_plus h b r e))))))

#print axioms Positive
#print axioms SquareNorm
#print axioms Ball
#print axioms Near
#print axioms positive_mark_iff
#print axioms positive_iff
#print axioms positive_code
#print axioms square_norm_iff
#print axioms ball_iff
#print axioms near_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
