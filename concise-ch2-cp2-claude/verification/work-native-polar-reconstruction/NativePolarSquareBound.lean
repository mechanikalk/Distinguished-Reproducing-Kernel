import NativeOutputSolution
import NativePolarSquareGrid

/-! Real square roots for classes represented by eventually nonnegative
rational sequences. Apply this construction to the gap between a bound and
a squared norm, including when the gap tends to zero. -/
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeIncidenceDiagram
open NativeCompletedScalarAlgebra (Scalar star)
open NativeCauchyScalarCompleteness (Close)
open NativeCauchyScalars (Sequence ofSequence sequenceAdd sequenceNeg sequenceMul
  sequenceStar sequenceConstant embed ofSequence_eq_iff)
open NativeGaussianRational (norm ofRat star_mul_self)

theorem square_of_rational_tail (a : Sequence) (q : Nat → Rat)
    (ha : ∀ n, a.values n=ofRat (q n)) (hq : ∃ N : Nat, ∀ n, N≤n → 0≤q n) :
    ∃ w : Scalar, star w=w ∧ star w*w=ofSequence a := by
  have hc : NativeCauchyScalars.Cauchy (fun n => ofRat (q n)) := by
    rw [← funext ha]
    exact a.cauchy
  obtain ⟨r,_,hr,he⟩ := rational_root_cauchy q hc hq
  let b : Sequence := ⟨fun n => ofRat (r n),hr⟩
  have hb : star (ofSequence b)=ofSequence b :=
    NativeCauchyScalars.ofSequence_eq_of_values_eq (sequenceStar b) b
      (funext fun n => NativeGaussianRational.star_ofRat (r n))
  refine ⟨ofSequence b,hb,?_⟩
  rw [hb]
  apply Eq.symm
  apply (ofSequence_eq_iff a (sequenceMul b b)).mpr
  have hv : (sequenceMul b b).values=fun n => ofRat (r n*r n) :=
    funext fun n => (NativeGaussianRational.ofRat_mul _ _).symm
  rw [hv,funext ha]
  exact he

theorem inside_of_close {x y : Scalar} {ε : Rat} (h : Close x y ε) : Inside x y ε := by
  obtain ⟨a,b,rfl,rfl,N,hN⟩ := h
  let d := sequenceAdd a (sequenceNeg b)
  let q (n : Nat) := ε-norm (d.values n)
  let gap := sequenceAdd (sequenceConstant (ofRat ε))
    (sequenceNeg (sequenceMul (sequenceStar d) d))
  have ht (n : Nat) : gap.values n=ofRat (q n) := by
    have hv : NativeGaussianRational.star (d.values n)*d.values n=ofRat (norm (d.values n)) :=
      star_mul_self (d.values n)
    change ofRat ε+ -(NativeGaussianRational.star (d.values n)*d.values n)=_
    rw [hv,show q n=ε+ -norm (d.values n) by unfold q; grind only,
      NativeGaussianRational.ofRat_add,NativeGaussianRational.ofRat_neg]
    rfl
  have hp : ∀ n, N≤n → 0≤q n := by
    intro n hn
    have hn' : norm (d.values n)<ε := hN n hn
    unfold q
    grind only
  obtain ⟨w,_,hw⟩ := square_of_rational_tail gap q ht ⟨N,hp⟩
  refine ⟨w,?_⟩
  change star (ofSequence d)*ofSequence d+star w*w=embed (ofRat ε)
  change star w*w=embed (ofRat ε)-star (ofSequence d)*ofSequence d at hw
  rw [hw]
  grind only

#print axioms square_of_rational_tail
#print axioms inside_of_close
end Concise.NativeIncidenceDiagram
