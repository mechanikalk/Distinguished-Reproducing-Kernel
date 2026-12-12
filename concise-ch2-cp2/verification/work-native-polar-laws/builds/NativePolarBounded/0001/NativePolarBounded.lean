import NativeLocalSolution

/-! Pointwise inversion on Gaussian-rational sequences. The squared
norm of each denominator is at least one from the first term, so
the reciprocal estimate supplies a Cauchy sequence directly. -/
set_option genInjectivity false
set_option maxHeartbeats 1600000
namespace Concise.NativeIncidenceDiagram
open NativeGaussianRational (Scalar norm star norm_nonneg square_nonneg mul_inv_cancel)
open NativeCauchyScalars (Sequence sequenceConstant sequenceAdd sequenceMul sequenceStar)
open NativeCauchyInverseSequences (inverseValues inverse_cauchy_of_away)

private theorem re_add_norm (x z : Scalar) (hx : 1 ≤ x.re) :
    1 ≤ (x + z * star z).re := by
  change 1 ≤ x.re + (z.re * z.re - z.im * -z.im)
  have h := norm_nonneg z
  unfold norm at h
  grind only

private theorem polar_inverse (a : Sequence) (ha : ∀ n, 1 ≤ (a.values n).re) :
    ∃ b : Sequence, ∀ n, a.values n * b.values n = 1 := by
  have bound (n) : 1 ≤ norm (a.values n) := by
    have h := ha n
    have hi := square_nonneg (a.values n).im
    have hr := square_nonneg ((a.values n).re - 1)
    unfold norm
    grind only
  have pos : (0 : Rat) < 1 := by decide
  have hc := inverse_cauchy_of_away a.cauchy ⟨1,pos,0,fun n _ => bound n⟩
  exact ⟨⟨inverseValues a.values,hc⟩,fun n =>
    mul_inv_cancel (NativeCauchyInverseEstimates.nonzero_of_lower pos (bound n))⟩

theorem polar_sequence (a : Sequence) :
    ∃ b : Sequence, ∀ n, (1 + a.values n * star (a.values n)) * b.values n = 1 :=
  polar_inverse (sequenceAdd (sequenceConstant 1) (sequenceMul a (sequenceStar a)))
    (fun n => re_add_norm 1 (a.values n) (by decide))

theorem polar_pair_sequence (a c : Sequence) :
    ∃ b : Sequence, ∀ n,
      (1 + a.values n * star (a.values n) + c.values n * star (c.values n)) * b.values n = 1 :=
  polar_inverse (sequenceAdd (sequenceAdd (sequenceConstant 1) (sequenceMul a (sequenceStar a)))
      (sequenceMul c (sequenceStar c)))
    (fun n => re_add_norm _ (c.values n) (re_add_norm 1 (a.values n) (by decide)))

#print axioms re_add_norm
#print axioms polar_inverse
#print axioms polar_sequence
#print axioms polar_pair_sequence
end Concise.NativeIncidenceDiagram
