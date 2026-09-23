import RootScalarClosure
import Drk.Papers.Common.Reproduction
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Logic.Function.Iterate

/-! Optional packet-scaling, Gram, coordinate, and abstract-closure diagnostics.
All packet entries now come from one calculated joint kernel/response return.
The reciprocal entry is applied before section evaluation in the tests below;
this input scaling is retained explicitly. The legacy
reciprocalRootAction is a quadratic packet diagnostic, not T_K.

The unscaled coefficient return is proved in RootScalarClosure without hreturn.
The conditional RH implications here still concern the distinct scaled action.
Historical names are retained so downstream diagnostic checks remain valid. -/

namespace CompactDualSpectrum

open MeasureTheory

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

/-- The packet reads its one character from the calculated joint return of
the existing response jet. All three entries use that same returned value. -/
noncomputable def arithmeticPacketFrame (s : ℂ) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let scaleCharacter := PowerSeries.coeff 0 (noncompactKernelResponseStep
    (noncompactCoefficient, (kernelScaleOrbit s t).1)).2
  Matrix.diagonal ![scaleCharacter, (star scaleCharacter)⁻¹,
    star scaleCharacter / scaleCharacter]

/-- Calculating the joint return recovers the original response-jet formula.
This is a theorem about the calculation, not an assigned coefficient equality. -/
theorem arithmeticPacketFrame_from_response_jet (s : ℂ) (t : ℝ) :
    arithmeticPacketFrame s t =
      let c := PowerSeries.coeff 0 (kernelScaleOrbit s t).1
      Matrix.diagonal ![c, (star c)⁻¹, star c / c] := by
  unfold arithmeticPacketFrame
  rw [noncompactKernelResponseStep_first_return]

/-- The arithmetic root and every packet coefficient have the same returned
scalar source at every iteration. No rootwise return hypothesis is supplied. -/
theorem arithmeticPacketFrame_from_joint_root_recursion
    (r : ArithmeticRoot) (t : ℝ) (n : ℕ) :
    arithmeticPacketFrame r.val t =
      let c := PowerSeries.coeff 0 (noncompactKernelResponseStep^[n]
        (noncompactCoefficient, arithmeticKernelReadout (rootScale t (rootVector r)))).2
      Matrix.diagonal ![c, (star c)⁻¹, star c / c] := by
  rw [arithmeticPacketFrame_from_response_jet, arithmeticRoot_scaled_joint_return,
    kernelScaleOrbit_constant]

theorem arithmeticPacketFrame_det_one (s : ℂ) (t : ℝ) :
    (arithmeticPacketFrame s t).det = 1 := by
  have hc := Complex.exp_ne_zero ((s - 1 / 2) * (t : ℂ))
  have hcstar : star (Complex.exp ((s - 1 / 2) * (t : ℂ))) ≠ 0 := by
    simpa only [star_ne_zero] using hc
  simp only [arithmeticPacketFrame_from_response_jet, kernelScaleOrbit_constant,
    Matrix.det_diagonal, Fin.prod_univ_three]
  dsimp
  field_simp

/-- Its first entry is the already constructed arithmetic scale character. -/
theorem arithmeticPacketFrame_root_character (r : ArithmeticRoot) (t : ℝ) :
    rootScale t (rootVector r) = (arithmeticPacketFrame r.val t) 0 0 • rootVector r := by
  simpa [arithmeticPacketFrame_from_response_jet] using rootScale_character t r

theorem arithmeticPacketFrame_reciprocal_norm {b : ℝ} (hb : 0 < b) (s : ℂ) :
    ‖(arithmeticPacketFrame s (Real.log b)) 1 1‖ ^ 2 = denominatorResidual b s := by
  rw [denominatorResidual_formula hb, Real.rpow_def_of_pos hb]
  have hre : ((s - 1 / 2) * (Real.log b : ℂ)).re =
      (s.re - 1 / 2) * Real.log b := by simp [Complex.mul_re]
  simp only [arithmeticPacketFrame_from_response_jet, kernelScaleOrbit_constant, Matrix.diagonal_apply_eq,
    Matrix.cons_val_one, Matrix.cons_val_zero, norm_inv, norm_star, Complex.norm_exp, hre]
  rw [← Real.exp_neg, pow_two, ← Real.exp_add]
  congr 1
  ring

/-- The reciprocal contraction is exactly one. Both entries come from the
same returned character; no equality of their squared magnitudes is used. -/
theorem arithmeticPacketFrame_reciprocal_pairing (s : ℂ) (t : ℝ) :
    (arithmeticPacketFrame s t) 0 0 * star ((arithmeticPacketFrame s t) 1 1) = 1 := by
  simp [arithmeticPacketFrame_from_response_jet, kernelScaleOrbit_constant,
    Complex.exp_ne_zero]

/-- Reciprocal endpoint scaling gives the original integral composition on
either signed branch. It does not require a critical-line or return premise. -/
theorem arithmeticKernel_reciprocal_composition (eps : ℤ) (r : ArithmeticRoot)
    (t : ℝ) (z w : CompactChart) :
    (∫ u, ((arithmeticPacketFrame r.val t) 0 0 * signedKernel eps z u) *
      star ((arithmeticPacketFrame r.val t) 1 1 * signedKernel eps w u)
      ∂signedSectionMeasure eps) =
      kernelSectionAction eps (fun u => signedKernel eps u w) z := by
  rw [kernelSectionAction_paired_composition, arithmeticPacketFrame_reciprocal_pairing,
    one_mul]

/-- Using the reciprocal entry at both endpoints instead calculates a
different composition, with the existing squared-modulus residual. -/
theorem arithmeticKernel_self_composition (eps : ℤ) {b : ℝ} (hb : 0 < b)
    (r : ArithmeticRoot) (z w : CompactChart) :
    (∫ u, ((arithmeticPacketFrame r.val (Real.log b)) 1 1 * signedKernel eps z u) *
      star ((arithmeticPacketFrame r.val (Real.log b)) 1 1 * signedKernel eps w u)
      ∂signedSectionMeasure eps) =
      (denominatorResidual b r.val : ℂ) *
        kernelSectionAction eps (fun u => signedKernel eps u w) z := by
  rw [kernelSectionAction_paired_composition]
  change ((arithmeticPacketFrame r.val (Real.log b)) 1 1 *
    (starRingEnd ℂ) ((arithmeticPacketFrame r.val (Real.log b)) 1 1)) * _ = _
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, arithmeticPacketFrame_reciprocal_norm hb]

/-- Equality of the reciprocal and self-pairing returns at one nonzero
diagonal evaluation is exactly the joint critical-line condition. This proves
both directions without asserting that every arithmetic root satisfies it. -/
theorem arithmeticKernel_joint_closure_iff (eps : ℤ) {b : ℝ}
    (hb : 0 < b) (hb1 : b ≠ 1) (r : ArithmeticRoot) (z : CompactChart)
    (hK : kernelSectionAction eps (fun u => signedKernel eps u z) z ≠ 0) :
    ((∫ u, ((arithmeticPacketFrame r.val (Real.log b)) 0 0 * signedKernel eps z u) *
      star ((arithmeticPacketFrame r.val (Real.log b)) 1 1 * signedKernel eps z u)
      ∂signedSectionMeasure eps) =
    (∫ u, ((arithmeticPacketFrame r.val (Real.log b)) 1 1 * signedKernel eps z u) *
      star ((arithmeticPacketFrame r.val (Real.log b)) 1 1 * signedKernel eps z u)
      ∂signedSectionMeasure eps)) ↔ r.val.re = 1 / 2 := by
  rw [arithmeticKernel_reciprocal_composition, arithmeticKernel_self_composition eps hb]
  constructor
  · intro h
    have hunit : (denominatorResidual b r.val : ℂ) = 1 :=
      mul_right_cancel₀ hK (by simpa only [one_mul] using h.symm)
    apply (denominatorResidual_one_iff hb hb1 r.val).mp
    exact_mod_cast hunit
  · intro h
    rw [(denominatorResidual_one_iff hb hb1 r.val).mpr h]
    simp

/-- Identify the candidate's maintained return with the actual reciprocal
contraction. This is an evaluated equality, not an additional closure field. -/
theorem arithmeticSectionStateCandidate_reciprocal_composition (eps : ℤ)
    (r : ArithmeticRoot) (t : ℝ) (f : CompactChart → ℂ) (z w : CompactChart) :
    (kernelSectionStateCandidate eps
      (fun u => (arithmeticPacketFrame r.val t) 1 1 * f u)).1 z w =
    (∫ u, ((arithmeticPacketFrame r.val t) 0 0 * signedKernel eps z u) *
      star ((arithmeticPacketFrame r.val t) 1 1 * signedKernel eps w u)
      ∂signedSectionMeasure eps) := by
  rw [arithmeticKernel_reciprocal_composition]
  rfl

/-- Comparing that same maintained return with self-pairing leaves the
residual explicitly. This calculation does not assert that it vanishes. -/
theorem arithmeticSectionStateCandidate_self_composition_defect (eps : ℤ)
    {b : ℝ} (hb : 0 < b) (r : ArithmeticRoot) (f : CompactChart → ℂ)
    (z w : CompactChart) :
    (kernelSectionStateCandidate eps
      (fun u => (arithmeticPacketFrame r.val (Real.log b)) 1 1 * f u)).1 z w -
    (∫ u, ((arithmeticPacketFrame r.val (Real.log b)) 1 1 * signedKernel eps z u) *
      star ((arithmeticPacketFrame r.val (Real.log b)) 1 1 * signedKernel eps w u)
      ∂signedSectionMeasure eps) =
      (1 - (denominatorResidual b r.val : ℂ)) *
        kernelSectionAction eps (fun u => signedKernel eps u w) z := by
  rw [arithmeticKernel_self_composition eps hb]
  change kernelSectionAction eps (fun u => signedKernel eps u w) z - _ = _
  ring

/-- Read both quantities from one joint return of the same reciprocal-scaled
root. The first is the maintained kernel reference, the second the squared
constant coefficient of the response; no independent returned value is used. -/
theorem reciprocalRoot_joint_return_pairings {b : ℝ} (hb : 0 < b)
    (r : ArithmeticRoot) (n : ℕ) :
    let returned := noncompactKernelResponseStep^[n]
      (noncompactCoefficient, (arithmeticPacketFrame r.val (Real.log b)) 1 1 •
        arithmeticKernelReadout (rootVector r))
    (returned.1 0, Complex.normSq (PowerSeries.coeff 0 returned.2)) =
      (1, denominatorResidual b r.val) := by
  dsimp only
  rw [noncompactKernelResponseStep_recursion]
  simp only [map_smul, arithmeticKernelReadout_normalized, smul_eq_mul, mul_one,
    Complex.normSq_eq_norm_sq, arithmeticPacketFrame_reciprocal_norm hb]
  norm_num [noncompactCoefficient]

/-- This is the requested equality of the two readouts of that same return.
Calculating both sides gives the critical-line condition, not an unconditional
rootwise equality. No full Gram or transport condition is introduced. -/
theorem reciprocalRoot_joint_pairing_identification_iff {b : ℝ}
    (hb : 0 < b) (hb1 : b ≠ 1) (r : ArithmeticRoot) (n : ℕ) :
    let returned := noncompactKernelResponseStep^[n]
      (noncompactCoefficient, (arithmeticPacketFrame r.val (Real.log b)) 1 1 •
        arithmeticKernelReadout (rootVector r))
    (Complex.normSq (PowerSeries.coeff 0 returned.2) = returned.1 0) ↔
      r.val.re = 1 / 2 := by
  have h := reciprocalRoot_joint_return_pairings hb r n
  have hk := congrArg Prod.fst h
  have hp := congrArg Prod.snd h
  dsimp only at hk hp ⊢
  rw [hp, hk]
  exact denominatorResidual_one_iff hb hb1 r.val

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

/-- One actual nonzero section evaluation suffices for the scalar criterion.
The conclusion is an equivalence, not a proof that the return occurs. -/
theorem reciprocalSectionResponse_squared_return_iff {b : ℝ}
    (hb : 0 < b) (hb1 : b ≠ 1) (r : ArithmeticRoot)
    (f : CompactChart → ℂ) (z : CompactChart)
    (hf : kernelSectionAction (-1) f z ≠ 0) :
    Complex.normSq (reciprocalSectionResponse r (Real.log b) f z) =
      Complex.normSq (kernelSectionAction (-1) f z) ↔ r.val.re = 1 / 2 := by
  rw [reciprocalSectionResponse_squared_readout hb]
  have hq : Complex.normSq (kernelSectionAction (-1) f z) ≠ 0 :=
    mt Complex.normSq_eq_zero.mp hf
  calc
    _ ↔ denominatorResidual b r.val = 1 := by
      constructor
      · intro h
        exact mul_right_cancel₀ hq (by simpa using h)
      · intro h
        simp [h]
    _ ↔ _ := denominatorResidual_one_iff hb hb1 r.val

/-- Closed expression for the radial section average derived in
radial-section-action.md. The hypergeometric integral identity itself has not
been formalized; this definition does not assert that identity. -/
noncomputable def radialMinusSectionFormula (s : ℂ) : ℂ :=
  Complex.Gamma (1 + 2 * s) * Complex.Gamma (3 - 2 * s) / 2

noncomputable def radialPlusSectionFormula (s : ℂ) : ℂ :=
  720 / (Complex.Gamma (4 + 2 * s) * Complex.Gamma (6 - 2 * s))

theorem radialMinusSectionFormula_ne_zero {s : ℂ}
    (hs : 0 < s.re ∧ s.re < 1) : radialMinusSectionFormula s ≠ 0 := by
  have ha : 0 < (1 + 2 * s).re := by
    simp only [Complex.add_re, Complex.mul_re]
    norm_num
    linarith [hs.1]
  have hb : 0 < (3 - 2 * s).re := by
    simp only [Complex.sub_re, Complex.mul_re]
    norm_num
    linarith [hs.2]
  exact div_ne_zero (mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos ha)
    (Complex.Gamma_ne_zero_of_re_pos hb)) (by norm_num)

theorem radialPlusSectionFormula_ne_zero {s : ℂ}
    (hs : 0 < s.re ∧ s.re < 1) : radialPlusSectionFormula s ≠ 0 := by
  have ha : 0 < (4 + 2 * s).re := by
    simp only [Complex.add_re, Complex.mul_re]
    norm_num
    linarith [hs.1]
  have hb : 0 < (6 - 2 * s).re := by
    simp only [Complex.sub_re, Complex.mul_re]
    norm_num
    linarith [hs.2]
  exact div_ne_zero (by norm_num) (mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos ha)
    (Complex.Gamma_ne_zero_of_re_pos hb))

/-- Positivity of the two evaluated squared readouts is derived, not supplied. -/
theorem radialSectionFormula_pairings_pos {s : ℂ} (hs : 0 < s.re ∧ s.re < 1) :
    0 < Complex.normSq (radialMinusSectionFormula s) ∧
      0 < Complex.normSq (radialPlusSectionFormula s) :=
  ⟨Complex.normSq_pos.mpr (radialMinusSectionFormula_ne_zero hs),
    Complex.normSq_pos.mpr (radialPlusSectionFormula_ne_zero hs)⟩

/-- The existing arithmetic character multiplies the evaluated radial average.
No arithmetic-root or closure premise is used in this scalar calculation. -/
theorem reciprocalRadialFormula_pairing {b : ℝ} (hb : 0 < b) (s C : ℂ) :
    Complex.normSq ((arithmeticPacketFrame s (Real.log b)) 1 1 * C) =
      denominatorResidual b s * Complex.normSq C := by
  rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq,
    arithmeticPacketFrame_reciprocal_norm hb]

theorem reciprocalRadialFormula_pairing_defect {b : ℝ} (hb : 0 < b) (s C : ℂ) :
    Complex.normSq ((arithmeticPacketFrame s (Real.log b)) 1 1 * C) -
      Complex.normSq C = (denominatorResidual b s - 1) * Complex.normSq C := by
  rw [reciprocalRadialFormula_pairing hb]
  ring

/-- The calculated Gamma readout removes the nonzero-pairing premise.
Preservation is still the left side of an equivalence, not its conclusion. -/
theorem reciprocalRadialMinus_pairing_return_iff {b : ℝ} (hb : 0 < b) (hb1 : b ≠ 1)
    {s : ℂ} (hs : 0 < s.re ∧ s.re < 1) :
    Complex.normSq ((arithmeticPacketFrame s (Real.log b)) 1 1 *
      radialMinusSectionFormula s) = Complex.normSq (radialMinusSectionFormula s) ↔
        s.re = 1 / 2 := by
  rw [reciprocalRadialFormula_pairing hb]
  have hq := ne_of_gt (radialSectionFormula_pairings_pos hs).1
  calc
    _ ↔ denominatorResidual b s = 1 := by
      constructor
      · intro h
        exact mul_right_cancel₀ hq (by simpa using h)
      · intro h
        simp [h]
    _ ↔ _ := denominatorResidual_one_iff hb hb1 s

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

/-- The reciprocal return condition is exactly preservation of the squared
constant coefficient between the scaled and unscaled joint returns. Both
outputs are calculated by the same recursion. This proves the equivalence,
not that either equivalent return condition holds for every arithmetic root. -/
theorem reciprocalRootResponse_return_iff_joint_pairing {b : ℝ} (hb : 0 < b)
    (r : ArithmeticRoot) (n : ℕ) :
    let original := noncompactKernelResponseStep^[n]
      (noncompactCoefficient, arithmeticKernelReadout (rootVector r))
    let scaled := noncompactKernelResponseStep^[n]
      (noncompactCoefficient, (arithmeticPacketFrame r.val (Real.log b)) 1 1 •
        arithmeticKernelReadout (rootVector r))
    reciprocalRootResponse r (Real.log b) = original.2 ↔
      Complex.normSq (PowerSeries.coeff 0 scaled.2) =
        Complex.normSq (PowerSeries.coeff 0 original.2) := by
  dsimp only
  simp only [noncompactKernelResponseStep_recursion]
  rw [reciprocalRootResponse_return_iff hb]
  simp only [map_smul, arithmeticKernelReadout_normalized, smul_eq_mul, mul_one,
    Complex.normSq_eq_norm_sq, norm_one, one_pow, arithmeticPacketFrame_reciprocal_norm hb]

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

/-- Exact return of this nonzero kernel already excludes every nontrivial
scalar return. Non-projectivity is derived, not supplied separately. -/
theorem compactClosure_nonprojective
    (S : Drk.ExactClosedState (compactKernelClosureProblem C)) :
    Drk.NonProjectiveExact (compactKernelClosureProblem C) := by
  apply S.toNonProjectiveExact
  rintro ⟨c, hc, hreturn⟩
  have h0 := congrArg (fun F => F (0, 0) (0, 0)) hreturn
  change C (signedKernel 1) (0, 0) (0, 0) =
    c * signedKernel 1 (0, 0) (0, 0) at h0
  apply hc
  simpa only [compactClosure_operator_kernel S, signedKernel_origin, mul_one] using h0.symm

/-- The root response and the returned kernel have the same normalization. -/
theorem compactClosure_constant_eq_root_coefficient
    (S : Drk.ExactClosedState (compactKernelClosureProblem C)) (r : ArithmeticRoot) :
    S.closureOutput.1 (0, 0) (0, 0) =
      PowerSeries.coeff 0 (arithmeticKernelReadout (rootVector r)) := by
  rw [compactClosure_constant_eq_one S, arithmeticKernelReadout_normalized]

/-- Evaluate the actual returned kernel inside the existing section integral.
The operator is not supplied independently: its kernel is S.closureOutput.1. -/
theorem compactClosure_section_evaluation
    (S : Drk.ExactClosedState (compactKernelClosureProblem C))
    (f : CompactChart → ℂ) (z : CompactChart) :
    (∫ w, S.closureOutput.1 z w * f w ∂signedSectionMeasure 1) =
      kernelSectionAction 1 f z := by
  simp only [compactClosure_kernel_component, kernelSectionAction]

/-- Genuine kernel-return residual at the same input. This vanishes by the
existing closure theorem, including when f is an arithmetic-scaled input. -/
theorem compactClosure_section_pairing_defect_zero
    (S : Drk.ExactClosedState (compactKernelClosureProblem C))
    (f : CompactChart → ℂ) (z : CompactChart) :
    Complex.normSq (∫ w, S.closureOutput.1 z w * f w ∂signedSectionMeasure 1) -
      Complex.normSq (kernelSectionAction 1 f z) = 0 := by
  simp only [compactClosure_section_evaluation, sub_self]

/-- Same arithmetic input on both sides of the closure comparison. No first
pass certificate or critical-line hypothesis is needed beyond S itself. -/
theorem compactClosure_arithmetic_pairing_defect_zero
    (S : Drk.ExactClosedState (compactKernelClosureProblem C))
    (r : ArithmeticRoot) (t : ℝ) (f : CompactChart → ℂ) (z : CompactChart) :
    Complex.normSq (∫ w, S.closureOutput.1 z w *
      ((arithmeticPacketFrame r.val t) 1 1 * f w) ∂signedSectionMeasure 1) -
      Complex.normSq (kernelSectionAction 1
        (fun w => (arithmeticPacketFrame r.val t) 1 1 * f w) z) = 0 :=
  compactClosure_section_pairing_defect_zero S _ z

/-- With the unscaled input on the right, the same closure evaluation gives
the calculated arithmetic difference instead. This is not the zero residual
of the preceding theorem: its two input sections are different. -/
theorem compactClosure_cross_input_pairing_difference
    (S : Drk.ExactClosedState (compactKernelClosureProblem C))
    {b : ℝ} (hb : 0 < b) (s : ℂ) (f : CompactChart → ℂ) (z : CompactChart) :
    Complex.normSq (∫ w, S.closureOutput.1 z w *
      ((arithmeticPacketFrame s (Real.log b)) 1 1 * f w) ∂signedSectionMeasure 1) -
      Complex.normSq (kernelSectionAction 1 f z) =
        (denominatorResidual b s - 1) * Complex.normSq (kernelSectionAction 1 f z) := by
  rw [compactClosure_section_evaluation, kernelSectionAction_squared_readout,
    Complex.normSq_eq_norm_sq, arithmeticPacketFrame_reciprocal_norm hb]
  ring

/-- Applying exact kernel return to the cross-input comparison leaves exactly
the critical-line criterion. The existing witness S has already been used. -/
theorem compactClosure_cross_input_pairing_zero_iff
    (S : Drk.ExactClosedState (compactKernelClosureProblem C))
    {b : ℝ} (hb : 0 < b) (hb1 : b ≠ 1) (s : ℂ)
    (f : CompactChart → ℂ) (z : CompactChart) (hf : kernelSectionAction 1 f z ≠ 0) :
    Complex.normSq (∫ w, S.closureOutput.1 z w *
      ((arithmeticPacketFrame s (Real.log b)) 1 1 * f w) ∂signedSectionMeasure 1) -
      Complex.normSq (kernelSectionAction 1 f z) = 0 ↔ s.re = 1 / 2 := by
  rw [compactClosure_cross_input_pairing_difference S hb]
  have hq : Complex.normSq (kernelSectionAction 1 f z) ≠ 0 :=
    mt Complex.normSq_eq_zero.mp hf
  simp only [mul_eq_zero, hq, or_false, sub_eq_zero]
  exact denominatorResidual_one_iff hb hb1 s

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
  have hpair := reciprocalRootResponse_return_iff_joint_pairing hb r 1
  simp only [noncompactKernelResponseStep_recursion, map_smul,
    arithmeticKernelReadout_normalized, smul_eq_mul, mul_one,
    Complex.normSq_eq_norm_sq, norm_one, one_pow,
    arithmeticPacketFrame_reciprocal_norm hb] at hpair
  rw [hpair, reciprocalRootResponse_constant hb, compactClosure_constant_eq_one S]
  exact_mod_cast (Iff.rfl : denominatorResidual b r.val = 1 ↔
    denominatorResidual b r.val = 1)

end OriginalClosure

/-- Conditional endpoint for the scaled packet diagnostic. Its return premise
is not supplied by the canonical section-coefficient reproduction theorem.
This implication is retained for comparison, not used by the unscaled core. -/
theorem riemannHypothesis_of_reciprocal_root_response {b : ℝ} (hb : 0 < b) (hb1 : b ≠ 1)
    (hreturn : ∀ r : ArithmeticRoot, riemannZeta r.val = 0 →
      reciprocalRootResponse r (Real.log b) = arithmeticKernelReadout (rootVector r)) :
    RiemannHypothesis := by
  apply riemannHypothesis_of_denominator_residual hb hb1
  intro r hr
  exact (reciprocalRootResponse_return_iff hb r).mp (hreturn r hr)

/-- Conditional endpoint for the evaluated joint-closure equality. The
rootwise equality is an explicit hypothesis, not a field added to ArithmeticRoot
or a consequence asserted from reciprocal reproduction alone. -/
theorem riemannHypothesis_of_joint_kernel_closure (eps : ℤ) {b : ℝ}
    (hb : 0 < b) (hb1 : b ≠ 1) (z : CompactChart)
    (hK : kernelSectionAction eps (fun u => signedKernel eps u z) z ≠ 0)
    (hjoint : ∀ r : ArithmeticRoot, riemannZeta r.val = 0 →
      (∫ u, ((arithmeticPacketFrame r.val (Real.log b)) 0 0 * signedKernel eps z u) *
        star ((arithmeticPacketFrame r.val (Real.log b)) 1 1 * signedKernel eps z u)
        ∂signedSectionMeasure eps) =
      (∫ u, ((arithmeticPacketFrame r.val (Real.log b)) 1 1 * signedKernel eps z u) *
        star ((arithmeticPacketFrame r.val (Real.log b)) 1 1 * signedKernel eps z u)
        ∂signedSectionMeasure eps)) :
    RiemannHypothesis := by
  apply riemannHypothesis_of_denominator_residual hb hb1
  intro r hr
  exact (denominatorResidual_one_iff hb hb1 r.val).mpr
    ((arithmeticKernel_joint_closure_iff eps hb hb1 r z hK).mp (hjoint r hr))


/-- The actual test integral in main-arithmetic-root-representation.tex, eq:test-map. -/
noncomputable def arithmeticTestResponse (h : ℝ → ℂ) (r : ArithmeticRoot) : ℂ :=
  ∫ u : ℝ, Complex.exp ((r.val - 1 / 2) * (u : ℂ)) * h u

theorem arithmeticTestResponse_integrable (h : ℝ → ℂ)
    (hc : Continuous h) (hs : HasCompactSupport h) (r : ArithmeticRoot) :
    Integrable (fun u : ℝ => Complex.exp ((r.val - 1 / 2) * (u : ℂ)) * h u) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul hc
  · exact hs.mul_left

/-- Exact translation covariance, pointwise at every arithmetic root. No line premise. -/
theorem arithmeticTestResponse_translate (h : ℝ → ℂ) (t : ℝ) (r : ArithmeticRoot) :
    arithmeticTestResponse (fun u => h (u - t)) r =
      Complex.exp ((r.val - 1 / 2) * (t : ℂ)) * arithmeticTestResponse h r := by
  unfold arithmeticTestResponse
  rw [← integral_add_right_eq_self
    (fun u : ℝ => Complex.exp ((r.val - 1 / 2) * (u : ℂ)) * h (u - t)) t]
  simp_rw [add_sub_cancel_right, Complex.ofReal_add, mul_add, Complex.exp_add]
  simpa only [mul_left_comm, mul_comm, mul_assoc] using
    integral_const_mul (Complex.exp ((r.val - 1 / 2) * (t : ℂ)))
      (fun u : ℝ => Complex.exp ((r.val - 1 / 2) * (u : ℂ)) * h u)

/-- The note's test intertwiner uses exactly the first character of the existing packet. -/
theorem arithmeticTestResponse_packet_character (h : ℝ → ℂ) (t : ℝ) (r : ArithmeticRoot) :
    arithmeticTestResponse (fun u => h (u - t)) r =
      (arithmeticPacketFrame r.val t) 0 0 * arithmeticTestResponse h r := by
  simpa [arithmeticPacketFrame_from_response_jet] using arithmeticTestResponse_translate h t r

noncomputable def compactKernelGram (nodes : Fin 3 → CompactChart) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => signedKernel 1 (nodes i) (nodes j)

theorem compactKernelGram_diagonal (nodes : Fin 3 → CompactChart) (i : Fin 3) :
    compactKernelGram nodes i i = (((1 + chartRadius (nodes i)) ^ 3 : ℝ) : ℂ) := by
  rw [compactKernelGram, signedKernel_plus]
  change (1 + ((nodes i).1 * (starRingEnd ℂ) (nodes i).1 +
    (nodes i).2 * (starRingEnd ℂ) (nodes i).2)) ^ 3 = _
  rw [Complex.mul_conj, Complex.mul_conj]
  simp [chartRadius]

/-- No independent positive-Gram assumption is needed for these kernel diagonals. -/
theorem compactKernelGram_diagonal_ne_zero (nodes : Fin 3 → CompactChart) (i : Fin 3) :
    compactKernelGram nodes i i ≠ 0 := by
  rw [compactKernelGram_diagonal]
  apply Complex.ofReal_ne_zero.mpr
  have h1 := Complex.normSq_nonneg (nodes i).1
  have h2 := Complex.normSq_nonneg (nodes i).2
  have hp : 0 < 1 + chartRadius (nodes i) := by dsimp [chartRadius]; linarith
  exact (pow_pos hp 3).ne'

private theorem diagonal_gram_return (d : Fin 3 → ℂ) (G : Matrix (Fin 3) (Fin 3) ℂ)
    (i : Fin 3) :
    ((Matrix.diagonal d).conjTranspose * G * Matrix.diagonal d) i i =
      ((‖d i‖ ^ 2 : ℝ) : ℂ) * G i i := by
  simp only [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  change (star (d i) * G i i) * d i = _
  calc
    _ = (star (d i) * d i) * G i i := by ring
    _ = _ := by
      change ((starRingEnd ℂ) (d i) * d i) * G i i = _
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

/-- The identity holds for any Gram matrix: only one reciprocal diagonal is involved. -/
theorem arithmetic_gram_return_eq_residual {b : ℝ} (hb : 0 < b) (s : ℂ)
    (G : Matrix (Fin 3) (Fin 3) ℂ) :
    ((arithmeticPacketFrame s (Real.log b)).conjTranspose * G *
      arithmeticPacketFrame s (Real.log b)) 1 1 =
      (denominatorResidual b s : ℂ) * G 1 1 := by
  have h := diagonal_gram_return
    ![Complex.exp ((s - 1 / 2) * (Real.log b : ℂ)),
      (star (Complex.exp ((s - 1 / 2) * (Real.log b : ℂ))))⁻¹,
      star (Complex.exp ((s - 1 / 2) * (Real.log b : ℂ))) /
        Complex.exp ((s - 1 / 2) * (Real.log b : ℂ))] G 1
  have heq : ((arithmeticPacketFrame s (Real.log b)).conjTranspose * G *
      arithmeticPacketFrame s (Real.log b)) 1 1 =
      ((‖(arithmeticPacketFrame s (Real.log b)) 1 1‖ ^ 2 : ℝ) : ℂ) * G 1 1 := by
    simpa [arithmeticPacketFrame_from_response_jet] using h
  rw [heq, arithmeticPacketFrame_reciprocal_norm hb]

/-- A calculated kernel-Gram ratio, not a definition of pair-valued DRK closure. -/
noncomputable def reciprocalKernelGramReturn (b : ℝ) (s : ℂ)
    (nodes : Fin 3 → CompactChart) : ℂ :=
  ((arithmeticPacketFrame s (Real.log b)).conjTranspose * compactKernelGram nodes *
    arithmeticPacketFrame s (Real.log b)) 1 1 / compactKernelGram nodes 1 1

theorem reciprocalKernelGramReturn_eq_residual {b : ℝ} (hb : 0 < b) (s : ℂ)
    (nodes : Fin 3 → CompactChart) :
    reciprocalKernelGramReturn b s nodes = (denominatorResidual b s : ℂ) := by
  rw [reciprocalKernelGramReturn, arithmetic_gram_return_eq_residual hb]
  exact mul_div_cancel_right₀ _ (compactKernelGram_diagonal_ne_zero nodes 1)

/-- One actual kernel diagonal suffices; no full matrix-invariance hypothesis. -/
theorem denominatorResidual_one_of_kernel_diagonal_return {b : ℝ} (hb : 0 < b) (s : ℂ)
    (nodes : Fin 3 → CompactChart)
    (hreturn : ((arithmeticPacketFrame s (Real.log b)).conjTranspose * compactKernelGram nodes *
      arithmeticPacketFrame s (Real.log b)) 1 1 = compactKernelGram nodes 1 1) :
    denominatorResidual b s = 1 := by
  have hc : (denominatorResidual b s : ℂ) = 1 :=
    scalar_coefficient_one_of_exact_return
      (compactKernelGram_diagonal_ne_zero nodes 1) hreturn
      (arithmetic_gram_return_eq_residual hb s (compactKernelGram nodes))
  exact_mod_cast hc

/-- This is exactly the old scalar condition, not an additional constraint. -/
theorem kernel_diagonal_return_iff_residual_one {b : ℝ} (hb : 0 < b) (s : ℂ)
    (nodes : Fin 3 → CompactChart) :
    ((arithmeticPacketFrame s (Real.log b)).conjTranspose * compactKernelGram nodes *
      arithmeticPacketFrame s (Real.log b)) 1 1 = compactKernelGram nodes 1 1 ↔
      denominatorResidual b s = 1 := by
  constructor
  · exact denominatorResidual_one_of_kernel_diagonal_return hb s nodes
  · intro h
    rw [arithmetic_gram_return_eq_residual hb, h]
    simp

/-- Reuses the existing endpoint. Nodes and their rootwise diagonal preservation
are explicit inputs, not a claimed construction of the native arithmetic readout. -/
theorem riemannHypothesis_of_root_kernel_diagonal_return {b : ℝ} (hb : 0 < b) (hb1 : b ≠ 1)
    (nodes : ArithmeticRoot → Fin 3 → CompactChart)
    (hreturn : ∀ r : ArithmeticRoot, riemannZeta r.val = 0 →
      ((arithmeticPacketFrame r.val (Real.log b)).conjTranspose * compactKernelGram (nodes r) *
        arithmeticPacketFrame r.val (Real.log b)) 1 1 = compactKernelGram (nodes r) 1 1) :
    RiemannHypothesis := by
  apply riemannHypothesis_of_denominator_residual hb hb1
  intro r hr
  exact denominatorResidual_one_of_kernel_diagonal_return hb r.val (nodes r) (hreturn r hr)

/-! Direct response-calculus specialization of the existing packet lift on a
compact affine chart. The action is computed, not asserted to be T_K-admitted. -/

noncomputable def arithmeticScaleReturn (s : ℂ) (t : ℝ) : ℝ :=
  ‖(arithmeticPacketFrame s t) 1 1‖ ^ 2

theorem arithmeticScaleReturn_exp (s : ℂ) (t : ℝ) :
    arithmeticScaleReturn s t = Real.exp ((1 - 2 * s.re) * t) := by
  have h := arithmeticPacketFrame_reciprocal_norm (Real.exp_pos t) s
  rw [Real.log_exp, denominatorResidual_formula (Real.exp_pos t),
    Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp] at h
  simpa only [arithmeticScaleReturn, mul_comm] using h

theorem arithmeticScaleReturn_hasDerivAt (s : ℂ) (t : ℝ) :
    HasDerivAt (arithmeticScaleReturn s)
      ((1 - 2 * s.re) * arithmeticScaleReturn s t) t := by
  have hf : arithmeticScaleReturn s = fun x => Real.exp ((1 - 2 * s.re) * x) :=
    funext (arithmeticScaleReturn_exp s)
  rw [hf]
  simpa [mul_comm] using
    (((hasDerivAt_id t).const_mul (1 - 2 * s.re)).exp)

/-- The complete scalar jet, not a finite truncation or an assumed response coefficient. -/
theorem arithmeticScaleReturn_jet (s : ℂ) (n : ℕ) :
    iteratedDeriv n (arithmeticScaleReturn s) =
      fun t => (1 - 2 * s.re) ^ n * arithmeticScaleReturn s t := by
  have hf : arithmeticScaleReturn s = fun x => Real.exp ((1 - 2 * s.re) * x) :=
    funext (arithmeticScaleReturn_exp s)
  simpa only [hf] using iteratedDeriv_exp_const_mul n (1 - 2 * s.re)

theorem arithmeticPacketFrame_determinant_channel_norm (s : ℂ) (t : ℝ) :
    ‖(arithmeticPacketFrame s t) 2 2‖ = 1 := by
  simp only [arithmeticPacketFrame_from_response_jet, kernelScaleOrbit_constant]
  change ‖star (Complex.exp ((s - 1 / 2) * (t : ℂ))) /
    Complex.exp ((s - 1 / 2) * (t : ℂ))‖ = 1
  rw [norm_div, norm_star, div_self (norm_ne_zero_iff.mpr (Complex.exp_ne_zero _))]

/-- Projective-chart readout of W acting on [0:1:1]. The denominator is the
existing determinant-line entry, not a newly chosen normalization. -/
noncomputable def compactReciprocalProbe (s : ℂ) (t : ℝ) : CompactChart :=
  (0, (arithmeticPacketFrame s t) 1 1 / (arithmeticPacketFrame s t) 2 2)

theorem compactReciprocalProbe_radius (s : ℂ) (t : ℝ) :
    chartRadius (compactReciprocalProbe s t) = arithmeticScaleReturn s t := by
  simp only [chartRadius, compactReciprocalProbe, Complex.normSq_eq_norm_sq, norm_div,
    arithmeticPacketFrame_determinant_channel_norm, div_one, arithmeticScaleReturn,
    norm_zero]
  norm_num

/-- Evaluation of the actual signed kernel, including its cubic degree. -/
theorem compactReciprocalProbe_kernel (s : ℂ) (t : ℝ) :
    signedKernel 1 (compactReciprocalProbe s t) (compactReciprocalProbe s t) =
      (((1 + arithmeticScaleReturn s t) ^ 3 : ℝ) : ℂ) := by
  have h := compactKernelGram_diagonal (fun _ => compactReciprocalProbe s t) 0
  simpa only [compactKernelGram, compactReciprocalProbe_radius] using h

noncomputable def compactReciprocalKernelValue (s : ℂ) (t : ℝ) : ℝ :=
  (signedKernel 1 (compactReciprocalProbe s t) (compactReciprocalProbe s t)).re

theorem compactReciprocalKernelValue_formula (s : ℂ) (t : ℝ) :
    compactReciprocalKernelValue s t = (1 + arithmeticScaleReturn s t) ^ 3 := by
  simp only [compactReciprocalKernelValue, compactReciprocalProbe_kernel, Complex.ofReal_re]

/-- Total derivative along the packet-induced geometric path. -/
theorem compactReciprocalKernelValue_hasDerivAt (s : ℂ) (t : ℝ) :
    HasDerivAt (compactReciprocalKernelValue s)
      (3 * (1 + arithmeticScaleReturn s t) ^ 2 *
        ((1 - 2 * s.re) * arithmeticScaleReturn s t)) t := by
  have hf : compactReciprocalKernelValue s =
      fun x => (1 + arithmeticScaleReturn s x) ^ 3 :=
    funext (compactReciprocalKernelValue_formula s)
  rw [hf]
  exact ((arithmeticScaleReturn_hasDerivAt s t).const_add 1).pow 3

theorem compactReciprocalKernelValue_first_jet (s : ℂ) :
    deriv (compactReciprocalKernelValue s) 0 = 12 * (1 - 2 * s.re) := by
  rw [(compactReciprocalKernelValue_hasDerivAt s 0).deriv]
  norm_num [arithmeticScaleReturn_exp]

theorem compactReciprocalKernelValue_stationary_iff (s : ℂ) :
    deriv (compactReciprocalKernelValue s) 0 = 0 ↔ s.re = 1 / 2 := by
  rw [compactReciprocalKernelValue_first_jet]
  constructor <;> intro h <;> linarith

/-- A single nonidentity scale and one raw kernel value suffice. This is a
calculation of the preservation condition, not a proof of root admission. -/
theorem compactReciprocalKernelValue_preserved_iff (s : ℂ) {t : ℝ} (ht : t ≠ 0) :
    compactReciprocalKernelValue s t = compactReciprocalKernelValue s 0 ↔
      s.re = 1 / 2 := by
  simp only [compactReciprocalKernelValue_formula, arithmeticScaleReturn_exp, mul_zero,
    Real.exp_zero]
  constructor
  · intro h
    have hbase := (Odd.pow_inj (by decide : Odd (3 : ℕ))).mp h
    have he : Real.exp ((1 - 2 * s.re) * t) = 1 := by linarith
    have hz := (Real.exp_eq_one_iff _).mp he
    have hrate := (mul_eq_zero.mp hz).resolve_right ht
    linarith
  · intro h
    simp [h]

/-- Affine action of the existing homogeneous packet, in the chart [z1:z2:1]. -/
noncomputable def arithmeticChartAction (s : ℂ) (t : ℝ) (z : CompactChart) : CompactChart :=
  ((arithmeticPacketFrame s t) 0 0 / (arithmeticPacketFrame s t) 2 2 * z.1,
    (arithmeticPacketFrame s t) 1 1 / (arithmeticPacketFrame s t) 2 2 * z.2)

/-- Forward homogeneous coordinate pullback, including both endpoint factors.
This is not kernelPacketGenerator or the pair-valued T_K. On the noncompact
branch it is an affine formula, not an assertion of ball admission. -/
noncomputable def arithmeticCoordinatePullback (eps : ℤ) (s : ℂ) (t : ℝ)
    (F : CompactChart → CompactChart → ℂ) (z w : CompactChart) : ℂ :=
  let d := (arithmeticPacketFrame s t) 2 2
  (d * star d) ^ (3 * eps) * F (arithmeticChartAction s t z) (arithmeticChartAction s t w)

private theorem complex_mul_star_norm_sq (a : ℂ) :
    a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm]
  change (starRingEnd ℂ) a * a = _
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

private theorem arithmeticChartAction_first_norm (s : ℂ) (t : ℝ) :
    ‖(arithmeticPacketFrame s t) 0 0 / (arithmeticPacketFrame s t) 2 2‖ ^ 2 =
      arithmeticScaleReturn s (-t) := by
  rw [norm_div, arithmeticPacketFrame_determinant_channel_norm, div_one,
    arithmeticScaleReturn_exp]
  have hre : ((s - 1 / 2) * (t : ℂ)).re = (s.re - 1 / 2) * t := by
    simp [Complex.mul_re]
  simp only [arithmeticPacketFrame_from_response_jet, kernelScaleOrbit_constant,
    Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
    Complex.norm_exp, hre]
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

private theorem arithmeticChartAction_second_norm (s : ℂ) (t : ℝ) :
    ‖(arithmeticPacketFrame s t) 1 1 / (arithmeticPacketFrame s t) 2 2‖ ^ 2 =
      arithmeticScaleReturn s t := by
  rw [norm_div, arithmeticPacketFrame_determinant_channel_norm, div_one]
  rfl

theorem arithmeticChartAction_overlap (s : ℂ) (t : ℝ) (z w : CompactChart) :
    chartOverlap (arithmeticChartAction s t z) (arithmeticChartAction s t w) =
      (arithmeticScaleReturn s (-t) : ℂ) * (z.1 * star w.1) +
      (arithmeticScaleReturn s t : ℂ) * (z.2 * star w.2) := by
  simp only [chartOverlap, arithmeticChartAction, star_mul]
  calc
    _ = ((arithmeticPacketFrame s t) 0 0 / (arithmeticPacketFrame s t) 2 2 *
          star ((arithmeticPacketFrame s t) 0 0 / (arithmeticPacketFrame s t) 2 2)) *
          (z.1 * star w.1) +
        ((arithmeticPacketFrame s t) 1 1 / (arithmeticPacketFrame s t) 2 2 *
          star ((arithmeticPacketFrame s t) 1 1 / (arithmeticPacketFrame s t) 2 2)) *
          (z.2 * star w.2) := by ring
    _ = _ := by
      rw [complex_mul_star_norm_sq, complex_mul_star_norm_sq,
        arithmeticChartAction_first_norm, arithmeticChartAction_second_norm]

/-- The actual determinant-line entry has unit norm; the endpoint product is
therefore exactly one for either sign, not omitted by convention. -/
theorem arithmeticCoordinatePullback_apply (eps : ℤ) (s : ℂ) (t : ℝ)
    (F : CompactChart → CompactChart → ℂ) (z w : CompactChart) :
    arithmeticCoordinatePullback eps s t F z w =
      F (arithmeticChartAction s t z) (arithmeticChartAction s t w) := by
  dsimp only [arithmeticCoordinatePullback]
  rw [complex_mul_star_norm_sq, arithmeticPacketFrame_determinant_channel_norm]
  norm_num

theorem arithmeticCoordinatePullback_zero (eps : ℤ) (s : ℂ)
    (F : CompactChart → CompactChart → ℂ) : arithmeticCoordinatePullback eps s 0 F = F := by
  funext z w
  rw [arithmeticCoordinatePullback_apply]
  simp [arithmeticChartAction, arithmeticPacketFrame_from_response_jet]

/-- Reversing the logarithmic scale reverses the same affine packet. -/
theorem arithmeticChartAction_inverse (s : ℂ) (t : ℝ) (z : CompactChart) :
    arithmeticChartAction s (-t) (arithmeticChartAction s t z) = z := by
  simp [arithmeticChartAction, arithmeticPacketFrame_from_response_jet, Complex.ofReal_neg,
    Complex.exp_neg, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

/-- The homogeneous kernel pullback is invertible before imposing any line
condition. This is an affine identity, not noncompact ball admission. -/
theorem arithmeticCoordinatePullback_inverse (eps : ℤ) (s : ℂ) (t : ℝ)
    (F : CompactChart → CompactChart → ℂ) :
    arithmeticCoordinatePullback eps s (-t) (arithmeticCoordinatePullback eps s t F) = F := by
  funext z w
  simp only [arithmeticCoordinatePullback_apply]
  have h := arithmeticChartAction_inverse s (-t)
  simp only [neg_neg] at h
  rw [h, h]

/-- The action is calculated on the same signed kernel, with all scale factors retained. -/
theorem arithmeticCoordinatePullback_signedKernel (eps : ℤ) (s : ℂ) (t : ℝ)
    (z w : CompactChart) :
    arithmeticCoordinatePullback eps s t (signedKernel eps) z w =
      (1 + (eps : ℂ) * ((arithmeticScaleReturn s (-t) : ℂ) * (z.1 * star w.1) +
        (arithmeticScaleReturn s t : ℂ) * (z.2 * star w.2))) ^ (3 * eps) := by
  rw [arithmeticCoordinatePullback_apply, signedKernel, arithmeticChartAction_overlap]

theorem arithmeticCoordinatePullback_signedKernel_of_line (eps : ℤ) (s : ℂ) (t : ℝ)
    (hs : s.re = 1 / 2) :
    arithmeticCoordinatePullback eps s t (signedKernel eps) = signedKernel eps := by
  funext z w
  rw [arithmeticCoordinatePullback_signedKernel]
  simp [arithmeticScaleReturn_exp, hs, signedKernel, chartOverlap]

/-- The earlier moving-point calculation is an evaluation of this kernel action. -/
theorem arithmeticCoordinatePullback_probe (s : ℂ) (t : ℝ) :
    (arithmeticCoordinatePullback 1 s t (signedKernel 1) (0, 1) (0, 1)).re =
      compactReciprocalKernelValue s t := by
  rw [arithmeticCoordinatePullback_apply]
  simp [arithmeticChartAction, compactReciprocalKernelValue, compactReciprocalProbe]

/-- Full compact-kernel preservation has the same critical-line condition as
its necessary diagonal test. The reverse direction preserves both signs. -/
theorem arithmeticCoordinatePullback_preserves_iff (s : ℂ) {t : ℝ} (ht : t ≠ 0) :
    arithmeticCoordinatePullback 1 s t (signedKernel 1) = signedKernel 1 ↔ s.re = 1 / 2 := by
  constructor
  · intro h
    have hp := congrArg (fun F : CompactChart → CompactChart → ℂ => (F (0, 1) (0, 1)).re) h
    change (arithmeticCoordinatePullback 1 s t (signedKernel 1) (0, 1) (0, 1)).re =
      (signedKernel 1 (0, 1) (0, 1)).re at hp
    rw [arithmeticCoordinatePullback_probe] at hp
    apply (compactReciprocalKernelValue_preserved_iff s ht).mp
    calc
      compactReciprocalKernelValue s t = (signedKernel 1 (0, 1) (0, 1)).re := hp
      _ = compactReciprocalKernelValue s 0 := by
        simp [compactReciprocalKernelValue, compactReciprocalProbe, arithmeticPacketFrame_from_response_jet]
  · exact arithmeticCoordinatePullback_signedKernel_of_line 1 s t

/-- The origin-fixing packet preserves the common Hermitian overlap exactly
on the unitary locus. This tests its calculated chart action, not a separately
supplied isometry. It is not a construction of the full curved manifolds. -/
theorem arithmeticChartAction_overlap_preserved_iff (s : ℂ) {t : ℝ} (ht : t ≠ 0) :
    (∀ z w, chartOverlap (arithmeticChartAction s t z) (arithmeticChartAction s t w) =
      chartOverlap z w) ↔ s.re = 1 / 2 := by
  constructor
  · intro h
    apply (arithmeticCoordinatePullback_preserves_iff s ht).mp
    funext z w
    rw [arithmeticCoordinatePullback_apply]
    simp only [signedKernel, h z w]
  · intro hs z w
    rw [arithmeticChartAction_overlap]
    simp [arithmeticScaleReturn_exp, hs, chartOverlap]

/-- Both readings use the same packet and overlap. Simultaneous preservation
is equivalent to its shared Hermitian restriction, not two independent actions.
The noncompact formula alone does not assert admission to the ball. -/
theorem arithmeticCoordinatePullback_dual_preservation_iff (s : ℂ) {t : ℝ}
    (ht : t ≠ 0) :
    (arithmeticCoordinatePullback (-1) s t (signedKernel (-1)) = signedKernel (-1) ∧
      arithmeticCoordinatePullback 1 s t (signedKernel 1) = signedKernel 1) ↔
    (∀ z w, chartOverlap (arithmeticChartAction s t z) (arithmeticChartAction s t w) =
      chartOverlap z w) := by
  rw [arithmeticChartAction_overlap_preserved_iff s ht]
  constructor
  · exact fun h => (arithmeticCoordinatePullback_preserves_iff s ht).mp h.2
  · intro hs
    exact ⟨arithmeticCoordinatePullback_signedKernel_of_line (-1) s t hs,
      arithmeticCoordinatePullback_signedKernel_of_line 1 s t hs⟩

/-- The same restriction is exactly the previously calculated joint integral
condition at one nonzero evaluation. No second packet or root-admission field
is introduced. Neither side is asserted for every arithmetic root. -/
theorem arithmeticKernel_joint_closure_iff_dual_preservation (eps : ℤ) {b : ℝ}
    (hb : 0 < b) (hb1 : b ≠ 1) (r : ArithmeticRoot) (z : CompactChart)
    (hK : kernelSectionAction eps (fun u => signedKernel eps u z) z ≠ 0) :
    ((∫ u, ((arithmeticPacketFrame r.val (Real.log b)) 0 0 * signedKernel eps z u) *
      star ((arithmeticPacketFrame r.val (Real.log b)) 1 1 * signedKernel eps z u)
      ∂signedSectionMeasure eps) =
    (∫ u, ((arithmeticPacketFrame r.val (Real.log b)) 1 1 * signedKernel eps z u) *
      star ((arithmeticPacketFrame r.val (Real.log b)) 1 1 * signedKernel eps z u)
      ∂signedSectionMeasure eps)) ↔
    (arithmeticCoordinatePullback (-1) r.val (Real.log b) (signedKernel (-1)) =
        signedKernel (-1) ∧
      arithmeticCoordinatePullback 1 r.val (Real.log b) (signedKernel 1) =
        signedKernel 1) := by
  have ht := Real.log_ne_zero_of_pos_of_ne_one hb hb1
  rw [arithmeticKernel_joint_closure_iff eps hb hb1 r z hK,
    arithmeticCoordinatePullback_dual_preservation_iff r.val ht,
    arithmeticChartAction_overlap_preserved_iff r.val ht]

/-- A generic off-line parameter passes determinant one but fails the joint
geometric test. This parameter is not asserted to be an arithmetic root. -/
theorem arithmeticPacket_det_one_not_dual_preserving :
    let s : ℂ := 3 / 4 + Complex.I
    (arithmeticPacketFrame s 1).det = 1 ∧
      ¬ (arithmeticCoordinatePullback (-1) s 1 (signedKernel (-1)) = signedKernel (-1) ∧
        arithmeticCoordinatePullback 1 s 1 (signedKernel 1) = signedKernel 1) := by
  dsimp only
  refine ⟨arithmeticPacketFrame_det_one _ _, ?_⟩
  rw [arithmeticCoordinatePullback_dual_preservation_iff _ one_ne_zero,
    arithmeticChartAction_overlap_preserved_iff _ one_ne_zero]
  norm_num

/-- The recursive chart orbit of the same packet; no new transport is chosen. -/
theorem arithmeticChartAction_iterate (s : ℂ) (t : ℝ) (n : ℕ) (z : CompactChart) :
    (arithmeticChartAction s t)^[n] z =
      (((arithmeticPacketFrame s t) 0 0 / (arithmeticPacketFrame s t) 2 2) ^ n * z.1,
        ((arithmeticPacketFrame s t) 1 1 / (arithmeticPacketFrame s t) 2 2) ^ n * z.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [arithmeticChartAction, pow_succ]
    apply Prod.ext <;> dsimp <;> ring

/-- Iterating the coordinate pullback, with its endpoint factors calculated.
This is not the response-generator recursion in AlgebraicClosure. -/
theorem arithmeticCoordinatePullback_iterate_apply (eps : ℤ) (s : ℂ) (t : ℝ) (n : ℕ)
    (F : CompactChart → CompactChart → ℂ) (z w : CompactChart) :
    (arithmeticCoordinatePullback eps s t)^[n] F z w =
      F ((arithmeticChartAction s t)^[n] z) ((arithmeticChartAction s t)^[n] w) := by
  induction n generalizing F z w with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, arithmeticCoordinatePullback_apply,
      Function.iterate_succ_apply', Function.iterate_succ_apply']

/-- Exact finite feedback on the same compact-kernel diagonal. -/
theorem arithmeticCoordinatePullback_iterate_probe (s : ℂ) (t : ℝ) (n : ℕ) :
    ((arithmeticCoordinatePullback 1 s t)^[n] (signedKernel 1) (0, 1) (0, 1)).re =
      (1 + arithmeticScaleReturn s t ^ n) ^ 3 := by
  rw [arithmeticCoordinatePullback_iterate_apply]
  have hr : chartRadius ((arithmeticChartAction s t)^[n] (0, 1)) =
      arithmeticScaleReturn s t ^ n := by
    rw [arithmeticChartAction_iterate]
    simp only [chartRadius, mul_zero, mul_one, Complex.normSq_eq_norm_sq,
      norm_pow, norm_zero]
    rw [← pow_mul, Nat.mul_comm n 2, pow_mul, arithmeticChartAction_second_norm]
    norm_num
  have hk := compactKernelGram_diagonal
    (fun _ => (arithmeticChartAction s t)^[n] (0, 1)) 0
  simpa only [compactKernelGram, hr, Complex.ofReal_re] using congrArg Complex.re hk

/-- A nonempty finite feedback loop closes exactly on the same line. Merely
defining the loop does not assert that its last kernel equals its first. -/
theorem arithmeticCoordinatePullback_recursive_return_iff (s : ℂ) {t : ℝ} (ht : t ≠ 0)
    {n : ℕ} (hn : n ≠ 0) :
    (arithmeticCoordinatePullback 1 s t)^[n] (signedKernel 1) = signedKernel 1 ↔
      s.re = 1 / 2 := by
  constructor
  · intro h
    have hp := congrArg (fun F : CompactChart → CompactChart → ℂ => (F (0, 1) (0, 1)).re) h
    change ((arithmeticCoordinatePullback 1 s t)^[n] (signedKernel 1) (0, 1) (0, 1)).re =
      (signedKernel 1 (0, 1) (0, 1)).re at hp
    rw [arithmeticCoordinatePullback_iterate_probe] at hp
    have hk : (signedKernel 1 (0, 1) (0, 1)).re = (1 + 1 : ℝ) ^ 3 := by
      norm_num [signedKernel, chartOverlap]
    rw [hk] at hp
    have hbase := (Odd.pow_inj (by decide : Odd (3 : ℕ))).mp hp
    have hrn : arithmeticScaleReturn s t ^ n = 1 := by linarith
    have hpos : 0 ≤ arithmeticScaleReturn s t := by
      rw [arithmeticScaleReturn_exp]
      exact (Real.exp_pos _).le
    have hr := (pow_eq_one_iff_of_nonneg hpos hn).mp hrn
    rw [arithmeticScaleReturn_exp] at hr
    have hz := (Real.exp_eq_one_iff _).mp hr
    have hrate := (mul_eq_zero.mp hz).resolve_right ht
    linarith
  · intro hs
    exact Function.iterate_fixed (arithmeticCoordinatePullback_signedKernel_of_line 1 s t hs) n

section OriginalClosure

variable {C : (CompactChart → CompactChart → ℂ) → (CompactChart → CompactChart → ℂ)}

/-- Compare the two actions at the same fixed probe, retaining the homogeneous
endpoint factors already evaluated in arithmeticCoordinatePullback_apply. -/
theorem arithmeticCoordinatePullback_closure_probe_defect
    (S : Drk.ExactClosedState (compactKernelClosureProblem C)) (s : ℂ) (t : ℝ) :
    (arithmeticCoordinatePullback 1 s t (signedKernel 1) (0, 1) (0, 1) -
      C (signedKernel 1) (0, 1) (0, 1)).re =
      (1 + Real.exp ((1 - 2 * s.re) * t)) ^ 3 - 8 := by
  rw [Complex.sub_re, compactClosure_operator_kernel S, arithmeticCoordinatePullback_probe,
    compactReciprocalKernelValue_formula, arithmeticScaleReturn_exp]
  norm_num [signedKernel, chartOverlap]

/-- Compare the coordinate pullback with the supplied kernel-closure component.
This condition is not the already-proved induced packet-generator identity. -/
theorem arithmeticCoordinatePullback_eq_closure_iff
    (S : Drk.ExactClosedState (compactKernelClosureProblem C)) (s : ℂ)
    {t : ℝ} (ht : t ≠ 0) :
    arithmeticCoordinatePullback 1 s t (signedKernel 1) = C (signedKernel 1) ↔
      s.re = 1 / 2 := by
  rw [compactClosure_operator_kernel S]
  exact arithmeticCoordinatePullback_preserves_iff s ht

/-- The original closure operator expressed in the packet's coordinates.
Coordinate conjugation is different from applying the pullback alone. -/
noncomputable def arithmeticConjugatedClosure
    (C : (CompactChart → CompactChart → ℂ) → (CompactChart → CompactChart → ℂ))
    (s : ℂ) (t : ℝ) (F : CompactChart → CompactChart → ℂ) :
    CompactChart → CompactChart → ℂ :=
  arithmeticCoordinatePullback 1 s t (C (arithmeticCoordinatePullback 1 s (-t) F))

theorem arithmeticConjugatedClosure_intertwines (s : ℂ) (t : ℝ)
    (F : CompactChart → CompactChart → ℂ) :
    arithmeticConjugatedClosure C s t (arithmeticCoordinatePullback 1 s t F) =
      arithmeticCoordinatePullback 1 s t (C F) := by
  rw [arithmeticConjugatedClosure, arithmeticCoordinatePullback_inverse]

theorem arithmeticConjugatedClosure_iterates (s : ℂ) (t : ℝ) (n : ℕ)
    (F : CompactChart → CompactChart → ℂ) :
    (arithmeticConjugatedClosure C s t)^[n] (arithmeticCoordinatePullback 1 s t F) =
      arithmeticCoordinatePullback 1 s t (C^[n] F) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, arithmeticConjugatedClosure_intertwines,
      Function.iterate_succ_apply']

/-- The coordinate image retains the same closure operation and transforms
its maintained kernel with the same endpoint factors. -/
noncomputable def arithmeticTransportedClosureProblem
    (C : (CompactChart → CompactChart → ℂ) → (CompactChart → CompactChart → ℂ))
    (s : ℂ) (t : ℝ) : Drk.ReproductionProblem where
  Point := CompactChart
  Kernel := arithmeticCoordinatePullback 1 s t (signedKernel 1)
  Closure := arithmeticConjugatedClosure C s t

/-- Transport the existing pair-valued closure event, with no new certificate
input. The produced states are unchanged labels in the transported chart. -/
noncomputable def arithmeticTransportedClosure
    (S : Drk.ExactClosedState (compactKernelClosureProblem C)) (s : ℂ) (t : ℝ) :
    Drk.ExactClosedState (arithmeticTransportedClosureProblem C s t) where
  State := S.State
  inputState := S.inputState
  closedState := S.closedState
  kernelPart := S.kernelPart
  maintainedKernel := arithmeticCoordinatePullback 1 s t S.maintainedKernel
  stateClosure := fun state =>
    (arithmeticCoordinatePullback 1 s t (S.stateClosure state).1, (S.stateClosure state).2)
  closure_preserves_kernel_component := by
    change arithmeticConjugatedClosure C s t
      (arithmeticCoordinatePullback 1 s t (signedKernel 1)) = _
    rw [arithmeticConjugatedClosure_intertwines]
    exact congrArg (arithmeticCoordinatePullback 1 s t) S.closure_preserves_kernel_component
  stateClosure_inputState_eq := by rw [S.stateClosure_inputState_eq]
  maintainedKernel_eq := congrArg (arithmeticCoordinatePullback 1 s t) S.maintainedKernel_eq
  kernel_mem_inputState := S.kernel_mem_inputState
  kernel_mem_closedState := S.kernel_mem_closedState
  extraState := S.extraState
  extra_mem_closedState := S.extra_mem_closedState
  extra_ne_kernelPart := S.extra_ne_kernelPart

theorem arithmeticTransportedClosure_output
    (S : Drk.ExactClosedState (compactKernelClosureProblem C)) (s : ℂ) (t : ℝ) :
    (arithmeticTransportedClosure S s t).closureOutput =
      (arithmeticCoordinatePullback 1 s t (signedKernel 1), S.closedState) :=
  (arithmeticTransportedClosure S s t).closureOutput_eq_kernel_closedState

/-- Returning to the original coordinates recovers K exactly. Neither
critical-line confinement nor a new reproduction witness is required. -/
theorem arithmeticTransportedClosure_return
    (S : Drk.ExactClosedState (compactKernelClosureProblem C)) (s : ℂ) (t : ℝ) :
    arithmeticCoordinatePullback 1 s (-t)
      (arithmeticTransportedClosure S s t).closureOutput.1 = signedKernel 1 := by
  rw [arithmeticTransportedClosure_output]
  exact arithmeticCoordinatePullback_inverse 1 s t (signedKernel 1)

/-- Exact closure survives the coordinate change for every parameter. It
returns the transformed kernel, not a new assertion of invariance of K. -/
theorem arithmeticConjugatedClosure_fixed
    (S : Drk.ExactClosedState (compactKernelClosureProblem C)) (s : ℂ) (t : ℝ) :
    arithmeticConjugatedClosure C s t (arithmeticCoordinatePullback 1 s t (signedKernel 1)) =
      arithmeticCoordinatePullback 1 s t (signedKernel 1) := by
  rw [arithmeticConjugatedClosure_intertwines, compactClosure_operator_kernel S]

/-- Forgetting the coordinate change in the returned kernel is precisely
the existing preservation condition, not part of conjugation. -/
theorem arithmeticTransportedClosure_same_kernel_iff
    (S : Drk.ExactClosedState (compactKernelClosureProblem C)) (s : ℂ)
    {t : ℝ} (ht : t ≠ 0) :
    (arithmeticTransportedClosure S s t).closureOutput.1 = signedKernel 1 ↔
      s.re = 1 / 2 := by
  rw [arithmeticTransportedClosure_output]
  exact arithmeticCoordinatePullback_preserves_iff s ht

/-- Reuse the original closure event when the kernel action has the same
value on K. All state data and the pair-valued transform are retained. -/
noncomputable def compactClosure_reuse
    (S : Drk.ExactClosedState (compactKernelClosureProblem C))
    {D : (CompactChart → CompactChart → ℂ) → (CompactChart → CompactChart → ℂ)}
    (hsame : D (signedKernel 1) = C (signedKernel 1)) :
    Drk.ExactClosedState (compactKernelClosureProblem D) :=
  { S with closure_preserves_kernel_component :=
      hsame.trans S.closure_preserves_kernel_component }

theorem compactClosure_reuse_output
    (S : Drk.ExactClosedState (compactKernelClosureProblem C))
    {D : (CompactChart → CompactChart → ℂ) → (CompactChart → CompactChart → ℂ)}
    (hsame : D (signedKernel 1) = C (signedKernel 1)) :
    (compactClosure_reuse S hsame).closureOutput = S.closureOutput := rfl

/-- Every finite iterate receives its certificate from the first event;
there is no new certificate or admission premise at step n. -/
noncomputable def compactClosure_iterated_certificate
    (S : Drk.ExactClosedState (compactKernelClosureProblem C)) (n : ℕ) :
    Drk.ExactClosedState (compactKernelClosureProblem (C^[n])) :=
  compactClosure_reuse S
    ((compactClosure_kernel_recursion S n).trans (compactClosure_operator_kernel S).symm)

theorem compactClosure_first_iff_all_iterations :
    Drk.ExactFixedPoint (compactKernelClosureProblem C) ↔
      ∀ n : ℕ, Drk.ExactFixedPoint (compactKernelClosureProblem (C^[n])) := by
  constructor
  · intro h n
    exact ⟨compactClosure_iterated_certificate h.data n⟩
  · intro h
    simpa only [Function.iterate_one] using h 1

/-- Evaluate that returned kernel at the existing arithmetic-root probe.
Evaluation does not assert that the probe is a member of S.closedState. -/
theorem compactClosure_arithmetic_probe
    (S : Drk.ExactClosedState (compactKernelClosureProblem C))
    (r : ArithmeticRoot) (t : ℝ) :
    S.closureOutput.1 (compactReciprocalProbe r.val t) (compactReciprocalProbe r.val t) =
      (((1 + arithmeticScaleReturn r.val t) ^ 3 : ℝ) : ℂ) := by
  rw [compactClosure_kernel_component S]
  exact compactReciprocalProbe_kernel r.val t

variable (S : ℝ → Drk.ExactClosedState (compactKernelClosureProblem C))

/-- P_K(D_t T_K) evaluated at fixed arguments is zero. No regularity of the
produced-state component is needed because the kernel component is constant. -/
theorem compactClosure_fixed_probe_deriv (z w : CompactChart) (t : ℝ) :
    deriv (fun x => (S x).closureOutput.1 z w) t = 0 := by
  simp only [compactClosure_kernel_component]
  exact deriv_const t _

/-- At moving arguments, exact return gives the original moving kernel value,
not its value at the initial probe. -/
theorem compactClosure_moving_probe_readout (s : ℂ) :
    (fun t => ((S t).closureOutput.1
      (compactReciprocalProbe s t) (compactReciprocalProbe s t)).re) =
      compactReciprocalKernelValue s := by
  funext t
  rw [compactClosure_kernel_component]
  rfl

theorem compactClosure_moving_probe_first_jet (s : ℂ) :
    deriv (fun t => ((S t).closureOutput.1
      (compactReciprocalProbe s t) (compactReciprocalProbe s t)).re) 0 =
      12 * (1 - 2 * s.re) := by
  rw [compactClosure_moving_probe_readout]
  exact compactReciprocalKernelValue_first_jet s

/-- Exact closure has zero returned-minus-original defect even at moving
arguments. Both kernels must be evaluated at the same arguments. -/
theorem compactClosure_moving_probe_defect (s : ℂ) :
    (fun t => (S t).closureOutput.1
      (compactReciprocalProbe s t) (compactReciprocalProbe s t) -
      signedKernel 1 (compactReciprocalProbe s t) (compactReciprocalProbe s t)) =
      (fun _ : ℝ => (0 : ℂ)) := by
  funext t
  rw [compactClosure_kernel_component]
  simp

end OriginalClosure

/-- This conditional coordinate-pullback test needs equality on K only,
not equality on all kernels. It is not an induced packet-action theorem. -/
theorem compactClosure_coordinate_pullback_of_identification
    {C : (CompactChart → CompactChart → ℂ) → (CompactChart → CompactChart → ℂ)}
    (S : Drk.ExactClosedState (compactKernelClosureProblem C)) (s : ℂ) (t : ℝ)
    (haction : arithmeticCoordinatePullback 1 s t (signedKernel 1) = C (signedKernel 1)) :
    arithmeticCoordinatePullback 1 s t (signedKernel 1) = signedKernel 1 :=
  compactClosure_operator_kernel (compactClosure_reuse S haction)

/-- When the original exact-closure witness is for this calculated action,
kernel preservation follows from that witness alone. No readout premise. -/
theorem compactClosure_coordinate_pullback_forces_line (s : ℂ) {t : ℝ} (ht : t ≠ 0)
    (S : Drk.ExactClosedState (compactKernelClosureProblem (arithmeticCoordinatePullback 1 s t))) :
    s.re = 1 / 2 :=
  (arithmeticCoordinatePullback_preserves_iff s ht).mp (compactClosure_operator_kernel S)

/-- The derivative-level specialization feeds the existing scalar endpoint.
Here hstationary is stationarity under movement of the probe. It does not
follow from zero returned-minus-original kernel defect. -/
theorem riemannHypothesis_of_compact_kernel_response
    (hstationary : ∀ r : ArithmeticRoot, riemannZeta r.val = 0 →
      deriv (compactReciprocalKernelValue r.val) 0 = 0) : RiemannHypothesis := by
  apply riemannHypothesis_of_denominator_residual (b := 2) (by norm_num) (by norm_num)
  intro r hr
  apply (denominatorResidual_one_iff (b := 2) (by norm_num) (by norm_num) r.val).mpr
  exact (compactReciprocalKernelValue_stationary_iff r.val).mp (hstationary r hr)

/-- hclosed supplies the first coordinate-pullback certificate at each covered
root. All later certificates follow from compactClosure_first_iff_all_iterations.
This endpoint does not construct the first certificates from the zero equation. -/
theorem riemannHypothesis_of_coordinate_pullback_closure {t : ℝ} (ht : t ≠ 0)
    (hclosed : ∀ r : ArithmeticRoot, riemannZeta r.val = 0 →
      Drk.ExactFixedPoint (compactKernelClosureProblem (arithmeticCoordinatePullback 1 r.val t))) :
    RiemannHypothesis := by
  apply riemannHypothesis_of_compact_kernel_response
  intro r hr
  apply (compactReciprocalKernelValue_stationary_iff r.val).mpr
  exact compactClosure_coordinate_pullback_forces_line r.val ht (hclosed r hr).data

/-- A separate coordinate-pullback endpoint. The hpullback premise is not
needed for, and is not supplied by, arithmeticScaleGenerator_eq_kernel_restriction. -/
theorem riemannHypothesis_of_identified_coordinate_pullback
    {C : (CompactChart → CompactChart → ℂ) → (CompactChart → CompactChart → ℂ)}
    (S : Drk.ExactClosedState (compactKernelClosureProblem C)) {t : ℝ} (ht : t ≠ 0)
    (hpullback : ∀ r : ArithmeticRoot, riemannZeta r.val = 0 →
      arithmeticCoordinatePullback 1 r.val t (signedKernel 1) = C (signedKernel 1)) :
    RiemannHypothesis := by
  apply riemannHypothesis_of_coordinate_pullback_closure ht
  intro r hr
  exact ⟨compactClosure_reuse S (hpullback r hr)⟩

/-- Audit the coordinate-pullback premise with a supplied closure witness.
This is not an audit of the induced response-generator identity. -/
theorem coordinate_pullback_identification_iff_RH
    {C : (CompactChart → CompactChart → ℂ) → (CompactChart → CompactChart → ℂ)}
    (S : Drk.ExactClosedState (compactKernelClosureProblem C)) {t : ℝ} (ht : t ≠ 0) :
    (∀ r : ArithmeticRoot, riemannZeta r.val = 0 →
      arithmeticCoordinatePullback 1 r.val t (signedKernel 1) = C (signedKernel 1)) ↔
      RiemannHypothesis := by
  constructor
  · exact riemannHypothesis_of_identified_coordinate_pullback S ht
  · intro hRH r hz
    apply (arithmeticCoordinatePullback_eq_closure_iff S r.val ht).mpr
    have hr := ((denominator_residual_at_zeta_roots_iff_RH (b := 2)
      (by norm_num) (by norm_num)).mpr hRH) r hz
    exact (denominatorResidual_one_iff (b := 2)
      (by norm_num) (by norm_num) r.val).mp hr

end CompactDualSpectrum

#print axioms CompactDualSpectrum.arithmeticTestResponse_integrable
#print axioms CompactDualSpectrum.arithmeticTestResponse_translate
#print axioms CompactDualSpectrum.arithmeticTestResponse_packet_character
#print axioms CompactDualSpectrum.compactKernelGram_diagonal_ne_zero
#print axioms CompactDualSpectrum.arithmetic_gram_return_eq_residual
#print axioms CompactDualSpectrum.reciprocalKernelGramReturn_eq_residual
#print axioms CompactDualSpectrum.denominatorResidual_one_of_kernel_diagonal_return
#print axioms CompactDualSpectrum.kernel_diagonal_return_iff_residual_one
#print axioms CompactDualSpectrum.riemannHypothesis_of_root_kernel_diagonal_return
#print axioms CompactDualSpectrum.arithmeticScaleReturn_exp
#print axioms CompactDualSpectrum.arithmeticScaleReturn_jet
#print axioms CompactDualSpectrum.arithmeticPacketFrame_determinant_channel_norm
#print axioms CompactDualSpectrum.compactReciprocalProbe_kernel
#print axioms CompactDualSpectrum.compactReciprocalKernelValue_hasDerivAt
#print axioms CompactDualSpectrum.compactReciprocalKernelValue_first_jet
#print axioms CompactDualSpectrum.compactReciprocalKernelValue_preserved_iff
#print axioms CompactDualSpectrum.arithmeticChartAction_overlap_preserved_iff
#print axioms CompactDualSpectrum.arithmeticCoordinatePullback_dual_preservation_iff
#print axioms CompactDualSpectrum.arithmeticKernel_joint_closure_iff_dual_preservation
#print axioms CompactDualSpectrum.arithmeticPacket_det_one_not_dual_preserving
#print axioms CompactDualSpectrum.arithmeticChartAction_overlap
#print axioms CompactDualSpectrum.arithmeticCoordinatePullback_apply
#print axioms CompactDualSpectrum.arithmeticCoordinatePullback_zero
#print axioms CompactDualSpectrum.arithmeticChartAction_inverse
#print axioms CompactDualSpectrum.arithmeticCoordinatePullback_inverse
#print axioms CompactDualSpectrum.arithmeticCoordinatePullback_signedKernel
#print axioms CompactDualSpectrum.arithmeticCoordinatePullback_signedKernel_of_line
#print axioms CompactDualSpectrum.arithmeticCoordinatePullback_probe
#print axioms CompactDualSpectrum.arithmeticCoordinatePullback_preserves_iff
#print axioms CompactDualSpectrum.arithmeticChartAction_iterate
#print axioms CompactDualSpectrum.arithmeticCoordinatePullback_iterate_apply
#print axioms CompactDualSpectrum.arithmeticCoordinatePullback_iterate_probe
#print axioms CompactDualSpectrum.arithmeticCoordinatePullback_recursive_return_iff
#print axioms CompactDualSpectrum.arithmeticCoordinatePullback_closure_probe_defect
#print axioms CompactDualSpectrum.arithmeticCoordinatePullback_eq_closure_iff
#print axioms CompactDualSpectrum.arithmeticConjugatedClosure_intertwines
#print axioms CompactDualSpectrum.arithmeticConjugatedClosure_iterates
#print axioms CompactDualSpectrum.arithmeticTransportedClosure
#print axioms CompactDualSpectrum.arithmeticTransportedClosure_output
#print axioms CompactDualSpectrum.arithmeticTransportedClosure_return
#print axioms CompactDualSpectrum.arithmeticConjugatedClosure_fixed
#print axioms CompactDualSpectrum.arithmeticTransportedClosure_same_kernel_iff
#print axioms CompactDualSpectrum.compactClosure_reuse
#print axioms CompactDualSpectrum.compactClosure_reuse_output
#print axioms CompactDualSpectrum.compactClosure_iterated_certificate
#print axioms CompactDualSpectrum.compactClosure_first_iff_all_iterations
#print axioms CompactDualSpectrum.compactClosure_arithmetic_probe
#print axioms CompactDualSpectrum.compactClosure_fixed_probe_deriv
#print axioms CompactDualSpectrum.compactClosure_moving_probe_readout
#print axioms CompactDualSpectrum.compactClosure_moving_probe_first_jet
#print axioms CompactDualSpectrum.compactClosure_moving_probe_defect
#print axioms CompactDualSpectrum.compactClosure_coordinate_pullback_of_identification
#print axioms CompactDualSpectrum.compactClosure_coordinate_pullback_forces_line
#print axioms CompactDualSpectrum.riemannHypothesis_of_compact_kernel_response
#print axioms CompactDualSpectrum.riemannHypothesis_of_coordinate_pullback_closure
#print axioms CompactDualSpectrum.riemannHypothesis_of_identified_coordinate_pullback
#print axioms CompactDualSpectrum.coordinate_pullback_identification_iff_RH

#print axioms CompactDualSpectrum.kernelScaleOrbit_constant
#print axioms CompactDualSpectrum.arithmeticPacketFrame_from_response_jet
#print axioms CompactDualSpectrum.arithmeticPacketFrame_from_joint_root_recursion
#print axioms CompactDualSpectrum.arithmeticPacketFrame_det_one
#print axioms CompactDualSpectrum.arithmeticPacketFrame_root_character
#print axioms CompactDualSpectrum.arithmeticPacketFrame_reciprocal_norm
#print axioms CompactDualSpectrum.arithmeticPacketFrame_reciprocal_pairing
#print axioms CompactDualSpectrum.arithmeticKernel_reciprocal_composition
#print axioms CompactDualSpectrum.arithmeticKernel_self_composition
#print axioms CompactDualSpectrum.arithmeticKernel_joint_closure_iff
#print axioms CompactDualSpectrum.arithmeticSectionStateCandidate_reciprocal_composition
#print axioms CompactDualSpectrum.arithmeticSectionStateCandidate_self_composition_defect
#print axioms CompactDualSpectrum.reciprocalRoot_joint_return_pairings
#print axioms CompactDualSpectrum.reciprocalRoot_joint_pairing_identification_iff
#print axioms CompactDualSpectrum.reciprocalSectionResponse_calculation
#print axioms CompactDualSpectrum.reciprocalSectionResponse_origin
#print axioms CompactDualSpectrum.reciprocalSectionResponse_squared_readout
#print axioms CompactDualSpectrum.reciprocalSectionResponse_squared_return_iff
#print axioms CompactDualSpectrum.radialSectionFormula_pairings_pos
#print axioms CompactDualSpectrum.reciprocalRadialFormula_pairing
#print axioms CompactDualSpectrum.reciprocalRadialFormula_pairing_defect
#print axioms CompactDualSpectrum.reciprocalRadialMinus_pairing_return_iff
#print axioms CompactDualSpectrum.reciprocalDensityResponse_calculation
#print axioms CompactDualSpectrum.reciprocalRootAction_eq_residual
#print axioms CompactDualSpectrum.reciprocalRootResponse_eq_residual
#print axioms CompactDualSpectrum.reciprocalRootResponse_constant
#print axioms CompactDualSpectrum.reciprocalRootResponse_return_iff
#print axioms CompactDualSpectrum.reciprocalRootResponse_return_iff_joint_pairing
#print axioms CompactDualSpectrum.reciprocalRootAction_iterate
#print axioms CompactDualSpectrum.reciprocalRootResponse_iterate_coefficient
#print axioms CompactDualSpectrum.reciprocalRootResponse_loop_iff
#print axioms CompactDualSpectrum.reciprocalRootResponse_moment_return_defect
#print axioms CompactDualSpectrum.compactClosure_kernel_component
#print axioms CompactDualSpectrum.compactClosure_operator_kernel
#print axioms CompactDualSpectrum.compactClosure_constant_eq_one
#print axioms CompactDualSpectrum.compactClosure_nonprojective
#print axioms CompactDualSpectrum.compactClosure_constant_eq_root_coefficient
#print axioms CompactDualSpectrum.compactClosure_section_evaluation
#print axioms CompactDualSpectrum.compactClosure_section_pairing_defect_zero
#print axioms CompactDualSpectrum.compactClosure_arithmetic_pairing_defect_zero
#print axioms CompactDualSpectrum.compactClosure_cross_input_pairing_difference
#print axioms CompactDualSpectrum.compactClosure_cross_input_pairing_zero_iff
#print axioms CompactDualSpectrum.reciprocalRootResponse_closure_coefficient_defect
#print axioms CompactDualSpectrum.reciprocalRootResponse_return_iff_closure_coefficient
#print axioms CompactDualSpectrum.riemannHypothesis_of_reciprocal_root_response
#print axioms CompactDualSpectrum.riemannHypothesis_of_joint_kernel_closure
#print axioms CompactDualSpectrum.compactClosure_kernel_recursion
#print axioms CompactDualSpectrum.compactClosure_construction_recursion
#print axioms CompactDualSpectrum.compactClosure_regenerated_certificate

#print axioms CompactDualSpectrum.scalar_coefficient_one_of_exact_return
