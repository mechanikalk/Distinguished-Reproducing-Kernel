import AlgebraicClosure
import ExactKernelReproduction
import KernelGeneratedAction

/-! One calculated recursion updates the kernel coefficients and the formal
root response together. The same moment multiplier acts on both components;
root coefficients are read from that response, not supplied independently.
The older coefficient API is recovered by taking coefficients of this step.

This is the angularly reduced formal calculation. It does not identify a
radial series with an integrable holomorphic section or define the full T_K
content update. No closure certificate or hreturn is used.

Scope caveat. At the canonical kernel every multiplier is one, so this step is
the identity on EVERY response (`noncompactKernelResponseStep_first_return` is
quantified over all `f`). Its fixed point therefore holds for every complex
parameter and is not a closure criterion for the critical line; see the
degeneracy audit in TwoSidedClosure.lean, which supplies the forward/adjoint
recursion whose return is the line. -/

namespace CompactDualSpectrum

/-- Synchronous kernel/response update. Both outputs use the multiplier
calculated from the same input kernel coefficients and the same moments. -/
noncomputable def noncompactKernelResponseStep
    (state : (ℕ → ℝ) × PowerSeries ℂ) : (ℕ → ℝ) × PowerSeries ℂ :=
  let multiplier := fun m => state.1 m * angularMoment m * noncompactRadialMoment m
  (fun m => multiplier m * state.1 m,
    PowerSeries.mk (fun m => (multiplier m : ℂ) * PowerSeries.coeff m state.2))

/-- The kernel component is the existing self-composition calculation. -/
theorem noncompactKernelResponseStep_fst (state : (ℕ → ℝ) × PowerSeries ℂ) :
    (noncompactKernelResponseStep state).1 = noncompactMomentClosure state.1 := by
  funext m
  dsimp [noncompactKernelResponseStep, noncompactMomentClosure]
  ring

/-- The reduced kernel update is autonomous: the response is not used to
reconstruct its first component. This is a property of this implemented step. -/
theorem noncompactKernelResponseStep_kernel_independent
    (k : ℕ → ℝ) (f g : PowerSeries ℂ) :
    (noncompactKernelResponseStep (k, f)).1 =
      (noncompactKernelResponseStep (k, g)).1 := rfl

theorem noncompactKernelResponseStep_iterated_fst
    (state : (ℕ → ℝ) × PowerSeries ℂ) (n : ℕ) :
    (noncompactKernelResponseStep^[n] state).1 = noncompactMomentClosure^[n] state.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', noncompactKernelResponseStep_fst, ih]

/-- Taking response coefficients recovers the existing fixed-kernel action.
This identity is proved from the common step, not an equivalence premise. -/
theorem noncompactKernelResponseStep_coefficients (f : PowerSeries ℂ) :
    (fun m => PowerSeries.coeff m (noncompactKernelResponseStep
      (noncompactCoefficient, f)).2) =
      noncompactSectionMomentAction (fun m => PowerSeries.coeff m f) := by
  funext m
  simp only [noncompactKernelResponseStep, PowerSeries.coeff_mk,
    noncompactSectionMomentAction]

/-- The evaluated moments produce the first joint return, including the
entire formal response. Neither component is assigned its desired output. -/
theorem noncompactKernelResponseStep_first_return (f : PowerSeries ℂ) :
    noncompactKernelResponseStep (noncompactCoefficient, f) =
      (noncompactCoefficient, f) := by
  -- Every reproduction multiplier is derived to be one, in both outputs.
  have hunit (m : ℕ) :
      noncompactCoefficient m * angularMoment m * noncompactRadialMoment m = 1 :=
    noncompact_section_multiplier m
  apply Prod.ext
  · funext m
    change (noncompactCoefficient m * angularMoment m * noncompactRadialMoment m) *
      noncompactCoefficient m = noncompactCoefficient m
    rw [hunit m, one_mul]
  · apply PowerSeries.ext
    intro m
    simp only [noncompactKernelResponseStep, PowerSeries.coeff_mk]
    rw [hunit m]
    simp

theorem noncompactKernelResponseStep_recursion (f : PowerSeries ℂ) (n : ℕ) :
    noncompactKernelResponseStep^[n] (noncompactCoefficient, f) =
      (noncompactCoefficient, f) :=
  Function.iterate_fixed (noncompactKernelResponseStep_first_return f) n

/-- Coefficient iteration is the readout of the same joint recursion. -/
theorem noncompactKernelResponseStep_coefficient_recursion (f : PowerSeries ℂ) (n : ℕ) :
    (fun m => PowerSeries.coeff m
      (noncompactKernelResponseStep^[n] (noncompactCoefficient, f)).2) =
      noncompactSectionMomentAction^[n] (fun m => PowerSeries.coeff m f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    have hk : (noncompactKernelResponseStep^[n] (noncompactCoefficient, f)).1 =
        noncompactCoefficient := by
      rw [noncompactKernelResponseStep_iterated_fst, noncompactMomentClosure_recursion]
    have hp : noncompactKernelResponseStep^[n] (noncompactCoefficient, f) =
        (noncompactCoefficient,
          (noncompactKernelResponseStep^[n] (noncompactCoefficient, f)).2) :=
      Prod.ext hk rfl
    rw [hp, noncompactKernelResponseStep_coefficients, ih]

/-- Every arithmetic response and the kernel return in the same iteration.
The response is the existing kernel readout of that root, with no new field. -/
theorem arithmeticRoot_joint_recursion (r : ArithmeticRoot) (n : ℕ) :
    noncompactKernelResponseStep^[n]
      (noncompactCoefficient, arithmeticKernelReadout (rootVector r)) =
      (noncompactCoefficient, arithmeticKernelReadout (rootVector r)) :=
  noncompactKernelResponseStep_recursion _ n

/-- The normalized root's scalar pairing and the maintained kernel reference
are identified inside one returned state, without a pairing-return premise. -/
theorem arithmeticRoot_joint_pairing_identification (r : ArithmeticRoot) (n : ℕ) :
    let returned := noncompactKernelResponseStep^[n]
      (noncompactCoefficient, arithmeticKernelReadout (rootVector r))
    Complex.normSq (PowerSeries.coeff 0 returned.2) = returned.1 0 := by
  dsimp only
  rw [arithmeticRoot_joint_recursion]
  norm_num [arithmeticKernelReadout_normalized, noncompactCoefficient]

/-- Reproduce the existing formal coefficients using the fixed kernel's
evaluated moment action, without an independently inserted root multiplier. -/
theorem arithmeticRootCoefficients_reproduced (r : ArithmeticRoot) :
    noncompactSectionMomentAction
      (fun m => PowerSeries.coeff m (arithmeticKernelReadout (rootVector r))) =
      (fun m => PowerSeries.coeff m (arithmeticKernelReadout (rootVector r))) := by
  rw [← noncompactKernelResponseStep_coefficients, noncompactKernelResponseStep_first_return]

theorem arithmeticRootCoefficients_return_one (r : ArithmeticRoot) :
    noncompactSectionMomentAction
      (fun m => PowerSeries.coeff m (arithmeticKernelReadout (rootVector r))) 0 = 1 := by
  rw [arithmeticRootCoefficients_reproduced]
  exact arithmeticKernelReadout_normalized r

/-- Every iteration feeds back the calculated coefficients. -/
theorem arithmeticRootCoefficients_recursion (r : ArithmeticRoot) (n : ℕ) :
    noncompactSectionMomentAction^[n]
      (fun m => PowerSeries.coeff m (arithmeticKernelReadout (rootVector r))) =
      (fun m => PowerSeries.coeff m (arithmeticKernelReadout (rootVector r))) := by
  rw [← noncompactKernelResponseStep_coefficient_recursion, arithmeticRoot_joint_recursion]

/-- The actual arithmetic-scaled response goes through the very same loop.
Its returned coefficient is computed from rootScale, not a second variable. -/
theorem arithmeticRoot_scaled_joint_return (r : ArithmeticRoot) (t : ℝ) (n : ℕ) :
    PowerSeries.coeff 0 (noncompactKernelResponseStep^[n]
      (noncompactCoefficient, arithmeticKernelReadout (rootScale t (rootVector r)))).2 =
      Complex.exp ((r.val - 1 / 2) * (t : ℂ)) := by
  rw [noncompactKernelResponseStep_recursion]
  simp only [rootScale_character, map_smul, arithmeticKernelReadout_normalized,
    smul_eq_mul, mul_one]

/-- Scope check: reproduction does not select a subset of complex parameters.
No arithmetic-zero premise enters this formal coefficient identity. -/
theorem radialResponseCoefficients_reproduced (s : ℂ) :
    noncompactSectionMomentAction
      (fun m => PowerSeries.coeff m (CompactDualKernelRoot.radialResponse s)) =
      (fun m => PowerSeries.coeff m (CompactDualKernelRoot.radialResponse s)) := by
  rw [← noncompactKernelResponseStep_coefficients, noncompactKernelResponseStep_first_return]

-- This is a formal response parameter, not an asserted arithmetic zero.
-- Both components close together even at this off-line parameter.
example (n : ℕ) :
    noncompactKernelResponseStep^[n]
      (noncompactCoefficient, CompactDualKernelRoot.radialResponse (1 / 4)) =
      (noncompactCoefficient, CompactDualKernelRoot.radialResponse (1 / 4)) :=
  noncompactKernelResponseStep_recursion _ n

/-- Connect the calculated kernel return to the root germ's normalization.
This uses no closure witness and concerns the unscaled germ only. -/
theorem compactMomentReturn_root_normalization (n : ℕ) (r : ArithmeticRoot) :
    compactMomentReturnedKernel n (0, 0) (0, 0) =
      PowerSeries.coeff 0 (arithmeticKernelReadout (rootVector r)) := by
  rw [compactMomentReturnedKernel_constant, arithmeticKernelReadout_normalized]

end CompactDualSpectrum

#print axioms CompactDualSpectrum.noncompactKernelResponseStep_fst
#print axioms CompactDualSpectrum.noncompactKernelResponseStep_kernel_independent
#print axioms CompactDualSpectrum.noncompactKernelResponseStep_iterated_fst
#print axioms CompactDualSpectrum.noncompactKernelResponseStep_coefficients
#print axioms CompactDualSpectrum.noncompactKernelResponseStep_first_return
#print axioms CompactDualSpectrum.noncompactKernelResponseStep_recursion
#print axioms CompactDualSpectrum.noncompactKernelResponseStep_coefficient_recursion
#print axioms CompactDualSpectrum.arithmeticRoot_joint_recursion
#print axioms CompactDualSpectrum.arithmeticRoot_joint_pairing_identification
#print axioms CompactDualSpectrum.arithmeticRootCoefficients_reproduced
#print axioms CompactDualSpectrum.arithmeticRootCoefficients_return_one
#print axioms CompactDualSpectrum.arithmeticRootCoefficients_recursion
#print axioms CompactDualSpectrum.arithmeticRoot_scaled_joint_return
#print axioms CompactDualSpectrum.radialResponseCoefficients_reproduced
#print axioms CompactDualSpectrum.compactMomentReturn_root_normalization
