import NativeOutputSolution

/-! A squared-radius bound expressed by the existence of a complementary
norm. The value of the second term is allowed to vanish on the boundary. -/
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeIncidenceDiagram
open NativeCompletedScalarAlgebra (Scalar star)
open NativeCauchyScalarCompleteness (Close)
open NativeCauchyScalars (Sequence ofSequence sequenceAdd sequenceNeg sequenceMul
  sequenceStar sequenceConstant embed ofSequence_eq_iff)
open NativeGaussianRational (norm ofRat star_mul_self)

def Inside (x y : Scalar) (ε : Rat) :=
  ∃ w : Scalar, star (x-y)*(x-y)+star w*w=embed (ofRat ε)

theorem norm_rat_difference (a b : Rat) :
    norm (ofRat a-ofRat b)=(a-b)*(a-b) := by
  have he : ofRat (a-b)=ofRat a-ofRat b := by
    rw [show a-b=a+ -b by grind only]
    rw [NativeGaussianRational.ofRat_add,NativeGaussianRational.ofRat_neg]
    rfl
  rw [← he,NativeHyperbolicRemainderBounds.norm_ofRat]
  grind only

theorem norm_sum_difference (a b : NativeGaussianRational.Scalar) (ε : Rat) :
    norm (NativeGaussianRational.star a*a+NativeGaussianRational.star b*b-ofRat ε) =
      (norm a+norm b-ε)*(norm a+norm b-ε) := by
  have ha : NativeGaussianRational.star a*a=ofRat (norm a) := star_mul_self a
  have hb : NativeGaussianRational.star b*b=ofRat (norm b) := star_mul_self b
  rw [ha,hb,← NativeGaussianRational.ofRat_add,norm_rat_difference]

theorem close_above_inside {x y : Scalar} {ε η : Rat} (hlt : ε<η) (h : Inside x y ε) :
    Close x y η := by
  have he : 0<η-ε := by grind only
  obtain ⟨w,hw⟩ := h
  obtain ⟨a,rfl⟩ := Quotient.exists_rep x
  obtain ⟨b,rfl⟩ := Quotient.exists_rep y
  obtain ⟨c,rfl⟩ := Quotient.exists_rep w
  let d := sequenceAdd a (sequenceNeg b)
  have eq := (ofSequence_eq_iff (sequenceAdd (sequenceMul (sequenceStar d) d)
    (sequenceMul (sequenceStar c) c)) (sequenceConstant (ofRat ε))).mp hw
  obtain ⟨N,hN⟩ := eq ((η-ε)*(η-ε)) (Rat.mul_pos he he)
  refine ⟨a,b,rfl,rfl,N,fun n hn => ?_⟩
  have hh := hN n hn
  change norm (NativeGaussianRational.star (d.values n)*d.values n+
    NativeGaussianRational.star (c.values n)*c.values n-ofRat ε) < (η-ε)*(η-ε) at hh
  rw [norm_sum_difference] at hh
  change norm (d.values n)<η
  have hc := NativeGaussianRational.norm_nonneg (c.values n)
  by_cases ht : norm (d.values n)<η
  · exact ht
  · have hp := Rat.mul_nonneg (show 0 ≤ norm (d.values n)+norm (c.values n)-η by grind)
      (show 0 ≤ norm (d.values n)+norm (c.values n)+η-2*ε by grind)
    grind only

theorem close_of_inside {x y : Scalar} {ε : Rat} (he : 0<ε) (h : Inside x y ε) :
    Close x y (2*ε) := close_above_inside (by grind only) h

#print axioms close_of_inside
end Concise.NativeIncidenceDiagram
