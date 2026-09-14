import AlgebraicClosure
import ExactKernelReproduction
import KernelGeneratedAction
import Drk.Papers.Common.Reproduction

/-! The rootwise scalar calculation and its comparison with kernel reproduction.
The moment operators in ExactKernelReproduction compute their own first return
and recursion. The quadratic packet action below is a separate calculation;
it has not been identified with the maintained component of T_K.
The endpoint remains conditional on exact return of that calculated action;
no rootwise identification is inserted as an axiom or record field.
Coordinate pullbacks and Gram diagnostics remain in ArithmeticKernelReturn. -/

namespace CompactDualSpectrum

/-- Compare the same nonzero returned value with exact closure and its scalar
calculation. This is cancellation, not a new definition of the closure action. -/
theorem scalar_coefficient_one_of_exact_return {V : Type*}
    [AddCommGroup V] [Module ℂ V] {returned K : V} {c : ℂ}
    (hK : K ≠ 0) (hclosure : returned = K) (hcalculation : returned = c • K) :
    c = 1 := by
  apply smul_left_injective ℂ hK
  calc
    c • K = returned := hcalculation.symm
    _ = K := hclosure
    _ = 1 • K := (one_smul ℂ K).symm

@[simp] theorem kernelScaleOrbit_constant (s : ℂ) (t : ℝ) :
    PowerSeries.coeff 0 (kernelScaleOrbit s t).1 =
      Complex.exp ((s - 1 / 2) * (t : ℂ)) := by
  simp [kernelScaleOrbit, kernelScaleJet, CompactDualKernelRoot.radialResponse_normalized]

/-- The packet reads its character from the existing response jet, including
the reciprocal and determinant-line entries generated from that one value. -/
noncomputable def arithmeticPacketFrame (s : ℂ) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let scaleCharacter := PowerSeries.coeff 0 (kernelScaleOrbit s t).1
  Matrix.diagonal ![scaleCharacter, (star scaleCharacter)⁻¹,
    star scaleCharacter / scaleCharacter]

/-- The existing packet's character is the normalized coefficient of the
derived response-jet orbit. Reciprocal and determinant entries are unchanged. -/
theorem arithmeticPacketFrame_from_response_jet (s : ℂ) (t : ℝ) :
    arithmeticPacketFrame s t =
      let c := PowerSeries.coeff 0 (kernelScaleOrbit s t).1
      Matrix.diagonal ![c, (star c)⁻¹, star c / c] := rfl

theorem arithmeticPacketFrame_det_one (s : ℂ) (t : ℝ) :
    (arithmeticPacketFrame s t).det = 1 := by
  have hc := Complex.exp_ne_zero ((s - 1 / 2) * (t : ℂ))
  have hcstar : star (Complex.exp ((s - 1 / 2) * (t : ℂ))) ≠ 0 := by
    simpa only [star_ne_zero] using hc
  simp only [arithmeticPacketFrame, kernelScaleOrbit_constant,
    Matrix.det_diagonal, Fin.prod_univ_three]
  dsimp
  field_simp

/-- Its first entry is the already constructed arithmetic scale character. -/
theorem arithmeticPacketFrame_root_character (r : ArithmeticRoot) (t : ℝ) :
    rootScale t (rootVector r) = (arithmeticPacketFrame r.val t) 0 0 • rootVector r := by
  simpa [arithmeticPacketFrame] using rootScale_character t r

theorem arithmeticPacketFrame_reciprocal_norm {b : ℝ} (hb : 0 < b) (s : ℂ) :
    ‖(arithmeticPacketFrame s (Real.log b)) 1 1‖ ^ 2 = denominatorResidual b s := by
  rw [denominatorResidual_formula hb, Real.rpow_def_of_pos hb]
  have hre : ((s - 1 / 2) * (Real.log b : ℂ)).re =
      (s.re - 1 / 2) * Real.log b := by simp [Complex.mul_re]
  simp only [arithmeticPacketFrame, kernelScaleOrbit_constant, Matrix.diagonal_apply_eq,
    Matrix.cons_val_one, Matrix.cons_val_zero, norm_inv, norm_star, Complex.norm_exp, hre]
  rw [← Real.exp_neg, pow_two, ← Real.exp_add]
  congr 1
  ring

/-- Evaluate the source's section operator on a section with the existing
reciprocal character. This is a P_- specialization, not an assignment of the
formal radial germ to an integrable section or a full T_K content update. -/
noncomputable def reciprocalSectionResponse (r : ArithmeticRoot) (t : ℝ)
    (f : CompactChart → ℂ) (z : CompactChart) : ℂ :=
  kernelSectionAction (-1) (fun w => (arithmeticPacketFrame r.val t) 1 1 * f w) z

theorem reciprocalSectionResponse_calculation (r : ArithmeticRoot) (t : ℝ)
    (f : CompactChart → ℂ) (z : CompactChart) :
    reciprocalSectionResponse r t f z =
      (arithmeticPacketFrame r.val t) 1 1 * kernelSectionAction (-1) f z :=
  kernelSectionAction_scale (-1) _ f z

theorem reciprocalSectionResponse_origin (r : ArithmeticRoot) (t : ℝ)
    (f : CompactChart → ℂ) :
    reciprocalSectionResponse r t f (0, 0) =
      (arithmeticPacketFrame r.val t) 1 1 *
        ∫ w, f w ∂signedSectionMeasure (-1) := by
  rw [reciprocalSectionResponse_calculation, kernelSectionAction_origin]

/-- A squared magnitude gives the residual on a squared observable, not on
the unsquared formal response used by reciprocalRootAction below. -/
theorem reciprocalSectionResponse_squared_readout {b : ℝ} (hb : 0 < b)
    (r : ArithmeticRoot) (f : CompactChart → ℂ) (z : CompactChart) :
    Complex.normSq (reciprocalSectionResponse r (Real.log b) f z) =
      denominatorResidual b r.val * Complex.normSq (kernelSectionAction (-1) f z) := by
  rw [reciprocalSectionResponse_calculation, Complex.normSq_mul,
    Complex.normSq_eq_norm_sq, arithmeticPacketFrame_reciprocal_norm hb]

theorem reciprocalDensityResponse_calculation {b : ℝ} (hb : 0 < b)
    (r : ArithmeticRoot) (f : CompactChart → ℂ) (z : CompactChart) :
    kernelDensityAction (-1)
      (fun w => Complex.normSq ((arithmeticPacketFrame r.val (Real.log b)) 1 1 * f w)) z =
      denominatorResidual b r.val *
        kernelDensityAction (-1) (fun w => Complex.normSq (f w)) z := by
  rw [kernelDensityAction_squared_input, Complex.normSq_eq_norm_sq,
    arithmeticPacketFrame_reciprocal_norm hb]

/-- Quadratic scaling by the reciprocal packet entry. This computes a packet
multiplier; it is not the section-amplitude action calculated above. Applying
the squared-observable multiplier directly to this formal radial series has not
been derived from either source operator or the whole-state T_K. -/
noncomputable def reciprocalRootAction (r : ArithmeticRoot) (t : ℝ)
    (f : PowerSeries ℂ) : PowerSeries ℂ :=
  star ((arithmeticPacketFrame r.val t) 1 1) •
    ((arithmeticPacketFrame r.val t) 1 1 • f)

/-- Apply the quadratic diagnostic to the canonical root response. -/
noncomputable def reciprocalRootResponse (r : ArithmeticRoot) (t : ℝ) : PowerSeries ℂ :=
  reciprocalRootAction r t (arithmeticKernelReadout (rootVector r))

theorem reciprocalRootAction_eq_residual {b : ℝ} (hb : 0 < b) (r : ArithmeticRoot)
    (f : PowerSeries ℂ) :
    reciprocalRootAction r (Real.log b) f = (denominatorResidual b r.val : ℂ) • f := by
  unfold reciprocalRootAction
  rw [smul_smul]
  change ((starRingEnd ℂ) ((arithmeticPacketFrame r.val (Real.log b)) 1 1) *
    (arithmeticPacketFrame r.val (Real.log b)) 1 1) • _ = _
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
    arithmeticPacketFrame_reciprocal_norm hb]

theorem reciprocalRootResponse_eq_residual {b : ℝ} (hb : 0 < b) (r : ArithmeticRoot) :
    reciprocalRootResponse r (Real.log b) =
      (denominatorResidual b r.val : ℂ) • arithmeticKernelReadout (rootVector r) :=
  reciprocalRootAction_eq_residual hb r _

/-- The response's proved normalization reads off the return coefficient. -/
theorem reciprocalRootResponse_constant {b : ℝ} (hb : 0 < b) (r : ArithmeticRoot) :
    PowerSeries.coeff 0 (reciprocalRootResponse r (Real.log b)) =
      (denominatorResidual b r.val : ℂ) := by
  rw [reciprocalRootResponse_eq_residual hb, map_smul,
    arithmeticKernelReadout_normalized]
  simp

/-- Exact return of this one response is precisely coefficient one. No node
assignment, native norm, or full Gram-matrix hypothesis is used. -/
theorem reciprocalRootResponse_return_iff {b : ℝ} (hb : 0 < b) (r : ArithmeticRoot) :
    reciprocalRootResponse r (Real.log b) = arithmeticKernelReadout (rootVector r) ↔
      denominatorResidual b r.val = 1 := by
  constructor
  · intro h
    have hc : (denominatorResidual b r.val : ℂ) = 1 :=
      scalar_coefficient_one_of_exact_return
        (arithmeticKernelReadout_ne_zero r) h (reciprocalRootResponse_eq_residual hb r)
    exact_mod_cast hc
  · intro h
    rw [reciprocalRootResponse_eq_residual hb, h]
    simp

/-- Every pass uses the same calculated action and retains its scalar factor. -/
theorem reciprocalRootAction_iterate {b : ℝ} (hb : 0 < b) (r : ArithmeticRoot)
    (n : ℕ) (f : PowerSeries ℂ) :
    (reciprocalRootAction r (Real.log b))^[n] f =
      (denominatorResidual b r.val : ℂ) ^ n • f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, reciprocalRootAction_eq_residual hb,
      smul_smul, pow_succ']

theorem reciprocalRootResponse_iterate_coefficient {b : ℝ} (hb : 0 < b)
    (r : ArithmeticRoot) (n : ℕ) :
    PowerSeries.coeff 0 ((reciprocalRootAction r (Real.log b))^[n]
      (arithmeticKernelReadout (rootVector r))) =
      ((denominatorResidual b r.val ^ n : ℝ) : ℂ) := by
  rw [reciprocalRootAction_iterate hb, map_smul, arithmeticKernelReadout_normalized]
  simp

/-- A nonempty closed loop of the calculated action is equivalent to one-step
return. Positivity of its squared-modulus multiplier excludes other roots of unity. -/
theorem reciprocalRootResponse_loop_iff {b : ℝ} (hb : 0 < b) (r : ArithmeticRoot)
    {n : ℕ} (hn : n ≠ 0) :
    (reciprocalRootAction r (Real.log b))^[n] (arithmeticKernelReadout (rootVector r)) =
      arithmeticKernelReadout (rootVector r) ↔
      reciprocalRootResponse r (Real.log b) = arithmeticKernelReadout (rootVector r) := by
  rw [reciprocalRootResponse_return_iff hb]
  constructor
  · intro hloop
    have h0 := congrArg (PowerSeries.coeff 0) hloop
    rw [reciprocalRootResponse_iterate_coefficient hb, arithmeticKernelReadout_normalized] at h0
    have hpow : denominatorResidual b r.val ^ n = 1 := by exact_mod_cast h0
    have hnonneg : 0 ≤ denominatorResidual b r.val := by
      rw [denominatorResidual_formula hb]
      positivity
    exact (pow_eq_one_iff_of_nonneg hnonneg hn).mp hpow
  · intro hc
    have hfix : reciprocalRootAction r (Real.log b)
        (arithmeticKernelReadout (rootVector r)) = arithmeticKernelReadout (rootVector r) :=
      (reciprocalRootResponse_return_iff hb r).mpr hc
    exact Function.iterate_fixed hfix n

/-- Connect the calculated kernel return to the root germ's normalization.
This uses no closure witness and concerns the unscaled germ only. -/
theorem compactMomentReturn_root_normalization (n : ℕ) (r : ArithmeticRoot) :
    compactMomentReturnedKernel n (0, 0) (0, 0) =
      PowerSeries.coeff 0 (arithmeticKernelReadout (rootVector r)) := by
  rw [compactMomentReturnedKernel_constant, arithmeticKernelReadout_normalized]

/-- Exact comparison with the distinct quadratic diagnostic. Computing the
kernel's first return does not replace this diagnostic's calculated factor. -/
theorem reciprocalRootResponse_moment_return_defect (n : ℕ)
    {b : ℝ} (hb : 0 < b) (r : ArithmeticRoot) :
    PowerSeries.coeff 0 (reciprocalRootResponse r (Real.log b)) -
      compactMomentReturnedKernel n (0, 0) (0, 0) =
        (denominatorResidual b r.val : ℂ) - 1 := by
  rw [reciprocalRootResponse_constant hb, compactMomentReturnedKernel_constant]

/-- The original DRK reproduction problem with the already defined compact
kernel. C is the maintained-kernel action of the supplied closure witness. -/
noncomputable def compactKernelClosureProblem
    (C : (CompactChart → CompactChart → ℂ) → (CompactChart → CompactChart → ℂ)) :
    Drk.ReproductionProblem where
  Point := CompactChart
  Kernel := signedKernel 1
  Closure := C

section OriginalClosure

variable {C : (CompactChart → CompactChart → ℂ) → (CompactChart → CompactChart → ℂ)}

/-- The returned first component is the same signed kernel, by the original
pair-valued closure theorem, not by a new root-preservation premise. -/
theorem compactClosure_kernel_component
    (S : Drk.ExactClosedState (compactKernelClosureProblem C)) :
    S.closureOutput.1 = signedKernel 1 := by
  exact congrArg Prod.fst S.closureOutput_eq_kernel_closedState

theorem compactClosure_operator_kernel
    (S : Drk.ExactClosedState (compactKernelClosureProblem C)) :
    C (signedKernel 1) = signedKernel 1 := by
  exact Drk.ExactFixedPoint.closure_kernel_component_eq S.toExactFixedPoint

/-- Recursive return of the kernel component. This does not freeze or identify
the successive produced states of the pair-valued transform. -/
theorem compactClosure_kernel_recursion
    (S : Drk.ExactClosedState (compactKernelClosureProblem C)) (n : ℕ) :
    C^[n] (signedKernel 1) = signedKernel 1 :=
  Function.iterate_fixed (compactClosure_operator_kernel S) n

/-- Any construction from the recursively returned kernel has the same value.
This establishes regeneration, not that a generated operator fixes its input. -/
theorem compactClosure_construction_recursion
    (S : Drk.ExactClosedState (compactKernelClosureProblem C))
    {Output : Type*} (build : (CompactChart → CompactChart → ℂ) → Output) (n : ℕ) :
    build (C^[n] (signedKernel 1)) = build (signedKernel 1) :=
  congrArg build (compactClosure_kernel_recursion S n)

/-- A conditional certificate-reuse helper, not a construction of the initial
certificate. The moment operators above calculate their first return directly. -/
noncomputable def compactClosure_regenerated_certificate
    (build : (CompactChart → CompactChart → ℂ) →
      (CompactChart → CompactChart → ℂ) → (CompactChart → CompactChart → ℂ))
    (S : Drk.ExactClosedState (compactKernelClosureProblem (build (signedKernel 1))))
    (n : ℕ) :
    Drk.ExactClosedState (compactKernelClosureProblem
      (build ((build (signedKernel 1))^[n] (signedKernel 1)))) := by
  rw [compactClosure_kernel_recursion S n]
  exact S

/-- Exact reproduction fixes the returned kernel's normalized constant term.
The value is computed from the existing signed kernel, not a new scalar field. -/
theorem compactClosure_constant_eq_one
    (S : Drk.ExactClosedState (compactKernelClosureProblem C)) :
    S.closureOutput.1 (0, 0) (0, 0) = 1 := by
  rw [compactClosure_kernel_component S]
  norm_num [signedKernel, chartOverlap]

/-- The root response and the returned kernel have the same normalization. -/
theorem compactClosure_constant_eq_root_coefficient
    (S : Drk.ExactClosedState (compactKernelClosureProblem C)) (r : ArithmeticRoot) :
    S.closureOutput.1 (0, 0) (0, 0) =
      PowerSeries.coeff 0 (arithmeticKernelReadout (rootVector r)) := by
  rw [compactClosure_constant_eq_one S, arithmeticKernelReadout_normalized]

/-- Exact comparison with the transformed coefficient, before asserting that
the quadratic reciprocal response is the returned DRK coefficient. -/
theorem reciprocalRootResponse_closure_coefficient_defect
    (S : Drk.ExactClosedState (compactKernelClosureProblem C))
    {b : ℝ} (hb : 0 < b) (r : ArithmeticRoot) :
    PowerSeries.coeff 0 (reciprocalRootResponse r (Real.log b)) -
      S.closureOutput.1 (0, 0) (0, 0) = (denominatorResidual b r.val : ℂ) - 1 := by
  rw [reciprocalRootResponse_constant hb, compactClosure_constant_eq_one S]

/-- Identifying this one transformed coefficient with the returned kernel
coefficient supplies precisely `hreturn`. Neither direction assumes it. -/
theorem reciprocalRootResponse_return_iff_closure_coefficient
    (S : Drk.ExactClosedState (compactKernelClosureProblem C))
    {b : ℝ} (hb : 0 < b) (r : ArithmeticRoot) :
    reciprocalRootResponse r (Real.log b) = arithmeticKernelReadout (rootVector r) ↔
      PowerSeries.coeff 0 (reciprocalRootResponse r (Real.log b)) =
        S.closureOutput.1 (0, 0) (0, 0) := by
  rw [reciprocalRootResponse_return_iff hb, reciprocalRootResponse_constant hb,
    compactClosure_constant_eq_one S]
  exact_mod_cast (Iff.rfl : denominatorResidual b r.val = 1 ↔
    denominatorResidual b r.val = 1)

end OriginalClosure

/-- The scalar endpoint on the canonical response. `hreturn` is a proof
argument to discharge from the rootwise coefficient identification, not a
request for a separate global transport or full pair-valued closure theorem. -/
theorem riemannHypothesis_of_reciprocal_root_response {b : ℝ} (hb : 0 < b) (hb1 : b ≠ 1)
    (hreturn : ∀ r : ArithmeticRoot, riemannZeta r.val = 0 →
      reciprocalRootResponse r (Real.log b) = arithmeticKernelReadout (rootVector r)) :
    RiemannHypothesis := by
  apply riemannHypothesis_of_denominator_residual hb hb1
  intro r hr
  exact (reciprocalRootResponse_return_iff hb r).mp (hreturn r hr)

end CompactDualSpectrum

#print axioms CompactDualSpectrum.scalar_coefficient_one_of_exact_return
#print axioms CompactDualSpectrum.kernelScaleOrbit_constant
#print axioms CompactDualSpectrum.arithmeticPacketFrame_from_response_jet
#print axioms CompactDualSpectrum.arithmeticPacketFrame_det_one
#print axioms CompactDualSpectrum.arithmeticPacketFrame_root_character
#print axioms CompactDualSpectrum.arithmeticPacketFrame_reciprocal_norm
#print axioms CompactDualSpectrum.reciprocalSectionResponse_calculation
#print axioms CompactDualSpectrum.reciprocalSectionResponse_origin
#print axioms CompactDualSpectrum.reciprocalSectionResponse_squared_readout
#print axioms CompactDualSpectrum.reciprocalDensityResponse_calculation
#print axioms CompactDualSpectrum.reciprocalRootAction_eq_residual
#print axioms CompactDualSpectrum.reciprocalRootResponse_eq_residual
#print axioms CompactDualSpectrum.reciprocalRootResponse_constant
#print axioms CompactDualSpectrum.reciprocalRootResponse_return_iff
#print axioms CompactDualSpectrum.reciprocalRootAction_iterate
#print axioms CompactDualSpectrum.reciprocalRootResponse_iterate_coefficient
#print axioms CompactDualSpectrum.reciprocalRootResponse_loop_iff
#print axioms CompactDualSpectrum.compactMomentReturn_root_normalization
#print axioms CompactDualSpectrum.reciprocalRootResponse_moment_return_defect
#print axioms CompactDualSpectrum.compactClosure_kernel_component
#print axioms CompactDualSpectrum.compactClosure_operator_kernel
#print axioms CompactDualSpectrum.compactClosure_constant_eq_one
#print axioms CompactDualSpectrum.compactClosure_constant_eq_root_coefficient
#print axioms CompactDualSpectrum.reciprocalRootResponse_closure_coefficient_defect
#print axioms CompactDualSpectrum.reciprocalRootResponse_return_iff_closure_coefficient
#print axioms CompactDualSpectrum.riemannHypothesis_of_reciprocal_root_response
#print axioms CompactDualSpectrum.compactClosure_kernel_recursion
#print axioms CompactDualSpectrum.compactClosure_construction_recursion
#print axioms CompactDualSpectrum.compactClosure_regenerated_certificate
