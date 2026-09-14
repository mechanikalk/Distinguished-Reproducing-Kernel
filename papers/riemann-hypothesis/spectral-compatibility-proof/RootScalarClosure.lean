import AlgebraicClosure
import ExactKernelReproduction
import KernelGeneratedAction

/-! Canonical reproduction uses the fixed kernel and its calculated moments.
No arithmetic character is multiplied into the input. The coefficient action
below is the angularly reduced section calculation, not kernel self-composition.

Applying that coefficient action to the formal root series proves coefficient
return without a certificate or hreturn. It does not identify the radial series
with an integrable holomorphic section: the same calculation holds for every
coefficient sequence and every complex Casimir parameter. The old scaled
packet calculation is retained separately in ArithmeticKernelReturn. -/

namespace CompactDualSpectrum

/-- Reproduce the existing formal coefficients using the fixed kernel's
evaluated moment action, without an independently inserted root multiplier. -/
theorem arithmeticRootCoefficients_reproduced (r : ArithmeticRoot) :
    noncompactSectionMomentAction
      (fun m => PowerSeries.coeff m (arithmeticKernelReadout (rootVector r))) =
      (fun m => PowerSeries.coeff m (arithmeticKernelReadout (rootVector r))) :=
  noncompactSectionMomentAction_first_return _

theorem arithmeticRootCoefficients_return_one (r : ArithmeticRoot) :
    noncompactSectionMomentAction
      (fun m => PowerSeries.coeff m (arithmeticKernelReadout (rootVector r))) 0 = 1 := by
  rw [arithmeticRootCoefficients_reproduced]
  exact arithmeticKernelReadout_normalized r

/-- Every iteration feeds back the calculated coefficients. -/
theorem arithmeticRootCoefficients_recursion (r : ArithmeticRoot) (n : ℕ) :
    noncompactSectionMomentAction^[n]
      (fun m => PowerSeries.coeff m (arithmeticKernelReadout (rootVector r))) =
      (fun m => PowerSeries.coeff m (arithmeticKernelReadout (rootVector r))) :=
  noncompactSectionMomentAction_recursion n _

/-- Scope check: reproduction does not select a subset of complex parameters.
No arithmetic-zero premise enters this formal coefficient identity. -/
theorem radialResponseCoefficients_reproduced (s : ℂ) :
    noncompactSectionMomentAction
      (fun m => PowerSeries.coeff m (CompactDualKernelRoot.radialResponse s)) =
      (fun m => PowerSeries.coeff m (CompactDualKernelRoot.radialResponse s)) :=
  noncompactSectionMomentAction_first_return _

/-- Connect the calculated kernel return to the root germ's normalization.
This uses no closure witness and concerns the unscaled germ only. -/
theorem compactMomentReturn_root_normalization (n : ℕ) (r : ArithmeticRoot) :
    compactMomentReturnedKernel n (0, 0) (0, 0) =
      PowerSeries.coeff 0 (arithmeticKernelReadout (rootVector r)) := by
  rw [compactMomentReturnedKernel_constant, arithmeticKernelReadout_normalized]

end CompactDualSpectrum

#print axioms CompactDualSpectrum.arithmeticRootCoefficients_reproduced
#print axioms CompactDualSpectrum.arithmeticRootCoefficients_return_one
#print axioms CompactDualSpectrum.arithmeticRootCoefficients_recursion
#print axioms CompactDualSpectrum.radialResponseCoefficients_reproduced
#print axioms CompactDualSpectrum.compactMomentReturn_root_normalization
