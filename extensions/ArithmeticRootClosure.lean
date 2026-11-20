import TwoSidedClosure

/-! Consequences of the arithmetic RH and Dirichlet GRH statements for the
`CompactDualSpectrum` paper's two-sided transport. `TwoSidedClosure` comes
from `papers/riemann-hypothesis/spectral-compatibility-proof-v2`. This module
keeps the imported arithmetic inputs explicit and uses the actual completed
Gaussian root set of that paper. -/

namespace CompactDualSpectrum

theorem arithmeticRH_twoSided_return (hRH : RiemannHypothesis) {t : ℝ} (ht : t ≠ 0) :
    ∀ r : ArithmeticRoot, riemannZeta r.val = 0 →
      twoSidedStep r.val t (arithmeticKernelReadout (rootVector r)) =
        arithmeticKernelReadout (rootVector r) :=
  (two_sided_closure_iff_RH ht).mpr hRH

theorem arithmeticRH_reciprocal_return (hRH : RiemannHypothesis) {b : ℝ}
    (hb : 0 < b) (hb1 : b ≠ 1) :
    ∀ r : ArithmeticRoot, riemannZeta r.val = 0 →
      reciprocalRootResponse r (Real.log b) = arithmeticKernelReadout (rootVector r) :=
  (reciprocal_hreturn_iff_RH hb hb1).mpr hRH

theorem arithmeticRH_compact_stationary (hRH : RiemannHypothesis) :
    ∀ r : ArithmeticRoot, riemannZeta r.val = 0 →
      deriv (compactReciprocalKernelValue r.val) 0 = 0 :=
  stationary_premise_iff_RH.mpr hRH

/-- Dirichlet GRH gives the joint kernel-and-response return on the entire
Gaussian arithmetic root set, including zeros of the beta factor alone. -/
theorem gaussianRoot_joint_return_of_dirichlet
    (hDir : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (r : ArithmeticRoot) {t : ℝ} (ht : t ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    (jointScaleStep r.val t)^[n] (signedKernel 1, arithmeticKernelReadout (rootVector r)) =
      (signedKernel 1, arithmeticKernelReadout (rootVector r)) := by
  apply (jointScaleStep_loop_iff r ht hn).mpr
  have hprod := (arithmeticXi_zero_iff r.property.1).mp r.property.2
  rcases mul_eq_zero.mp hprod with hz | hβ
  · apply hDir 1 (1 : DirichletCharacter ℂ 1) r.val r.property.1.1 r.property.1.2
    simpa only [DirichletCharacter.LFunction_modOne_eq] using hz
  · exact hDir 4 chi4 r.val r.property.1.1 r.property.1.2 hβ

end CompactDualSpectrum

#print axioms CompactDualSpectrum.arithmeticRH_twoSided_return
#print axioms CompactDualSpectrum.arithmeticRH_reciprocal_return
#print axioms CompactDualSpectrum.arithmeticRH_compact_stationary
#print axioms CompactDualSpectrum.gaussianRoot_joint_return_of_dirichlet
