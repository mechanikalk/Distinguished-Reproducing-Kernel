import AdjointReturn
import ZetaAdjointLaw
import ArithmeticRootClosure
import ReciprocalPacketGeometry

/-! Appendix B. These statements use the existing root type, scale action,
and reproduction operator. The separate arithmetic project exports the
arithmetic result ZetaAdjointLaw via PublishedReturn.lean. -/

namespace CompactDualSpectrum
open CompactDualKernelRoot
open scoped ComplexConjugate

/-- The adjoint for the reciprocal Hermitian form, whose matrix squares to I. -/
noncomputable def reciprocalAdjoint (A : Matrix (Fin 3) (Fin 3) ℂ) :=
  reciprocalHermitianForm * (A.conjTranspose * reciprocalHermitianForm)

/-- No condition on the root or scale. This adjoint is for the indefinite form. -/
theorem reciprocal_packet_adjoint_return (s : ℂ) (t : ℝ) (k : ℕ) :
    reciprocalAdjoint (arithmeticPacketFrame s t ^ k) * arithmeticPacketFrame s t ^ k = 1 := by
  rw [reciprocalAdjoint, Matrix.mul_assoc,
    (arithmeticPacketFrame_pow_preserves_reciprocal_form s t k).1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reciprocalHermitianForm, Matrix.mul_apply, Fin.sum_univ_three]

/-- Positive coefficient adjoint at the original label, for the entire series,
with no choice of a representative or of an initial coefficient. -/
def EveryZeroReturns : Prop :=
  ∀ (s : ℂ), riemannZeta s = 0 → (¬ ∃ k : ℕ, s = -2 * (k + 1)) →
    ∀ (t : ℝ) (n : ℕ) (F : PowerSeries ℂ), reproducedLoop s s t n F = F

/-- The paper's return and the arithmetic statement are equivalent.
The forward step of the proof tests a single normalized solution at t = 1.
The reverse step just substitutes the equality of labels. -/
theorem everyZeroReturns_iff_law : EveryZeroReturns ↔ ZetaAdjointLaw := by
  constructor
  · intro ret
    apply zetaAdjointLaw_iff.mpr
    intro s hz hnt _
    have h := ret s hz hnt 1 0 (radialResponse s)
    rw [reproducedLoop_same] at h
    exact (twoSidedStep_return_iff s one_ne_zero (radialResponse_ne_zero s)).mp h
  · intro law s hz hnt t n F
    have h := reproducedLoop_reflected s t n F
    rw [(law s hz hnt).1] at h
    exact h

/-- A check on the original normalized arithmetic readout by a second route.
The existing arithmetic transfer treats nonzero time. Zero time is automatic. -/
theorem arithmetic_readout_return_iff_law :
    (∀ (r : ArithmeticRoot), riemannZeta r.val = 0 → ∀ (t : ℝ) (n : ℕ),
      reproducedLoop r.val r.val t n (arithmeticKernelReadout (rootVector r)) =
        arithmeticKernelReadout (rootVector r)) ↔ ZetaAdjointLaw := by
  rw [zetaAdjointLaw_iff]
  constructor
  · intro ret
    apply (two_sided_closure_iff_RH (t := 1) one_ne_zero).mp
    intro r hz
    rw [← reproducedLoop_same r.val 1 0]
    exact ret r hz 1 0
  · intro arith r hz t n
    rw [reproducedLoop_same]
    by_cases ht : t = 0
    · simp [ht, twoSidedStep_eq, scaleCharacter_normSq]
    · exact arithmeticRH_twoSided_return arith ht r hz

/-- At every nonzero scale the reflected and original adjoints agree on the full
response exactly when the scale jet is fixed by conjugate reflection. -/
theorem return_iff_fixed_jet (s : ℂ) {t : ℝ} (ht : t ≠ 0) (n : ℕ) :
    reproducedLoop s s t n (radialResponse s) =
      reproducedLoop s (conj (1 - s)) t n (radialResponse s) ↔
      kernelScaleJet (conj (1 - s)) = kernelScaleJet s := by
  rw [reproducedLoop_reflected, reproducedLoop_same,
    twoSidedStep_return_iff s ht (radialResponse_ne_zero s),
    kernelScaleJet_eq_iff, fixed_label_iff_line]

end CompactDualSpectrum

#print axioms CompactDualSpectrum.reciprocal_packet_adjoint_return
#print axioms CompactDualSpectrum.everyZeroReturns_iff_law
#print axioms CompactDualSpectrum.arithmetic_readout_return_iff_law
#print axioms CompactDualSpectrum.return_iff_fixed_jet
