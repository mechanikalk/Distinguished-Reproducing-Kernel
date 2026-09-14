import RootScalarClosure
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Logic.Function.Iterate

/-! Supplementary Gram and coordinate calculations for RootScalarClosure.
Gram-diagonal return uses the same scalar cancellation as the core response.
The homogeneous coordinate pullback is separate from the induced response
generator; its conditional tests do not add requirements to the scalar route. -/

namespace CompactDualSpectrum

open MeasureTheory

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
  simpa [arithmeticPacketFrame] using arithmeticTestResponse_translate h t r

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
    simpa [arithmeticPacketFrame] using h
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
  simp only [arithmeticPacketFrame, kernelScaleOrbit_constant]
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
  simp only [arithmeticPacketFrame, kernelScaleOrbit_constant,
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
  simp [arithmeticChartAction, arithmeticPacketFrame]

/-- Reversing the logarithmic scale reverses the same affine packet. -/
theorem arithmeticChartAction_inverse (s : ℂ) (t : ℝ) (z : CompactChart) :
    arithmeticChartAction s (-t) (arithmeticChartAction s t z) = z := by
  simp [arithmeticChartAction, arithmeticPacketFrame, Complex.ofReal_neg,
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
        simp [compactReciprocalKernelValue, compactReciprocalProbe, arithmeticPacketFrame]
  · exact arithmeticCoordinatePullback_signedKernel_of_line 1 s t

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
