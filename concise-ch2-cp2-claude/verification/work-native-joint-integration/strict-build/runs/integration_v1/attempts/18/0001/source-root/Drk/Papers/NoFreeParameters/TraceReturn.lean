import Drk.Papers.DistinguishedReproducingKernel.ReturnBalance
import Drk.Papers.DistinguishedReproducingKernel.RecursiveResponse
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Instances.Matrix

/-!
Trace identities for the SAME full matrix response, including off-diagonal
coupling. No horizontal scalar-action or covariance condition is used.

The determinant's derivative is computed, not supplied. A verified local
formula identifying the actual returned kernel with det(U) acting on K then
connects datum stationarity to complex trace zero. The Hermitian determinant
formula det(U) * conj(det(U)) instead yields only real trace zero. Neither
formula is silently asserted for an arbitrary ClosureProposal.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.TraceReturn

open Drk.DRK Filter Topology
open scoped Matrix.Norms.Elementwise

local instance : NormedSpace ℝ ℂ := NormedSpace.restrictScalars ℝ ℂ ℂ
local instance : IsScalarTower ℝ ℂ ℂ where
  smul_assoc r c v := by
    change ((r : ℂ) * c) * v = (r : ℂ) * (c * v)
    exact mul_assoc (r : ℂ) c v

section Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

private def determinantMap : ContinuousMultilinearMap ℂ (fun _ : n => n → ℂ) ℂ where
  toMultilinearMap := Matrix.detRowAlternating.toMultilinearMap
  cont := continuous_id.matrix_det

private theorem det_update_identity (i : n) (v : n → ℂ) :
    (Matrix.updateRow (1 : Matrix n n ℂ) i v).det = v i := by
  have hv : (∑ k, v k • (1 : Matrix n n ℂ) k) = v := by
    ext j
    simp [Matrix.one_apply, Pi.smul_apply, Finset.sum_apply]
  simpa only [hv, Matrix.det_one, smul_eq_mul, mul_one] using
    Matrix.det_updateRow_sum (1 : Matrix n n ℂ) i v

/-- Jacobi's identity at identity, with the entire matrix retained. -/
-- Review role: SUPPORT | TraceReturn.determinant_derivative_apply
theorem determinant_derivative_apply (Q : Matrix n n ℂ) :
    determinantMap.linearDeriv (1 : Matrix n n ℂ) Q = Q.trace := by
  rw [ContinuousMultilinearMap.linearDeriv_apply]
  change (∑ i, (Matrix.updateRow (1 : Matrix n n ℂ) i (Q i)).det) = Q.trace
  simp only [det_update_identity, Matrix.trace, Matrix.diag_apply]

/-- Differentiate the actual matrix curve, not just the linear trial I+tQ. -/
-- Review role: BRIDGE | TraceReturn.determinant_hasDerivAt
theorem determinant_hasDerivAt (U : ℝ → Matrix n n ℂ) (Q : Matrix n n ℂ)
    (hzero : U 0 = 1) (hderiv : HasDerivAt U Q 0) :
    HasDerivAt (fun t => (U t).det) Q.trace 0 := by
  have hd := (determinantMap.hasFDerivAt (1 : Matrix n n ℂ)).restrictScalars ℝ
  rw [← hzero] at hd
  have h := hd.comp_hasDerivAt 0 hderiv
  change HasDerivAt (fun t => (U t).det) (determinantMap.linearDeriv (U 0) Q) 0 at h
  simpa only [hzero, determinant_derivative_apply] using h

/-- Determinant-one flow alone supplies its infinitesimal trace balance.
No axis form or symmetry of the generator is needed for this step. -/
-- Review role: BRIDGE | TraceReturn.trace_zero_of_determinant_one
theorem trace_zero_of_determinant_one (U : ℝ → Matrix n n ℂ) (Q : Matrix n n ℂ)
    (hzero : U 0 = 1) (hderiv : HasDerivAt U Q 0)
    (hdet : ∀ᶠ t in 𝓝 (0 : ℝ), (U t).det = 1) : Q.trace = 0 :=
  (determinant_hasDerivAt U Q hzero hderiv).unique
    ((hasDerivAt_const (0 : ℝ) (1 : ℂ)).congr_of_eventuallyEq hdet)

/-- Supplies the existing represented-Euler route without its former
horizontal sign-flip and swap inputs to the trace calculation. -/
-- Review role: BRIDGE | TraceReturn.trace_zero_of_euler_determinant
theorem trace_zero_of_euler_determinant (Q : Matrix n n ℂ)
    (hdet : ∀ᶠ t in 𝓝 (0 : ℝ),
      ((Real.cos t : ℂ) • (1 : Matrix n n ℂ) + (Real.sin t : ℂ) • Q).det = 1) :
    Q.trace = 0 := by
  apply trace_zero_of_determinant_one _ Q (by simp) _ hdet
  simpa using ((Real.hasDerivAt_cos 0).ofReal_comp.smul_const (1 : Matrix n n ℂ)).add
    ((Real.hasDerivAt_sin 0).ofReal_comp.smul_const Q)

/-- The source's Hermitian determinant pairing retains both endpoints. -/
-- Review role: BRIDGE | TraceReturn.hermitian_determinant_hasDerivAt
theorem hermitian_determinant_hasDerivAt
    (U : ℝ → Matrix n n ℂ) (Q : Matrix n n ℂ)
    (hzero : U 0 = 1) (hderiv : HasDerivAt U Q 0) :
    HasDerivAt (fun t => (U t).det * star ((U t).det))
      (Q.trace + star Q.trace) 0 := by
  simpa only [hzero, Matrix.det_one, star_one, mul_one, one_mul] using
    (determinant_hasDerivAt U Q hzero hderiv).mul
      (determinant_hasDerivAt U Q hzero hderiv).star

omit [DecidableEq n] in
/-- In a specified decomposition the cross-block couplings are unrestricted.
They do not contribute to the first-order determinant trace at identity. -/
-- Review role: SUPPORT | TraceReturn.coupled_block_trace
theorem coupled_block_trace {m : Type*} [Fintype m]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ)
    (C : Matrix n m ℂ) (D : Matrix n n ℂ) :
    (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

end Matrix

section ActualReturn
variable {Kernel State : Type*}
    [NormedAddCommGroup Kernel] [NormedSpace ℂ Kernel]
    [NormedAddCommGroup State]
    {n : Type*} [Fintype n] [DecidableEq n]

local instance : NormedSpace ℝ Kernel := NormedSpace.restrictScalars ℝ ℂ Kernel
local instance : IsScalarTower ℝ ℂ Kernel where
  smul_assoc r c v := by
    change ((r : ℂ) * c) • v = (r : ℂ) • (c • v)
    exact mul_smul (r : ℂ) c v

/-- Exact kernel return is stationary along an admitted curve. No ambient
open domain or derivative of the whole successor is required. -/
-- Review role: BRIDGE | TraceReturn.actual_return_hasDerivAt_zero
theorem actual_return_hasDerivAt_zero
    (P : ClosureProposal Kernel State) (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    (γ : ℝ → State) (hadm : ∀ᶠ t in 𝓝 (0 : ℝ), D.admitted (γ t)) :
    HasDerivAt (fun t => ReturnBalance.kernelReturn P (γ t)) 0 0 := by
  apply (hasDerivAt_const (0 : ℝ) P.kernel).congr_of_eventuallyEq
  filter_upwards [hadm] with t ht
  obtain ⟨s, hs⟩ := B.continues ht
  exact ReturnBalance.kernelReturn_of_output P hs.2.1

/-- The first variation of the determinant-return formula is trace(Q) K.
The formula concerns the actual returned kernel; it is not a trace premise. -/
-- Review role: BRIDGE | TraceReturn.actual_determinant_return_derivative
theorem actual_determinant_return_derivative
    (P : ClosureProposal Kernel State) (γ : ℝ → State)
    (U : ℝ → Matrix n n ℂ) (Q : Matrix n n ℂ)
    (hzero : U 0 = 1) (hderiv : HasDerivAt U Q 0)
    (hformula : ∀ᶠ t in 𝓝 (0 : ℝ),
      ReturnBalance.kernelReturn P (γ t) = (U t).det • P.kernel) :
    HasDerivAt (fun t => ReturnBalance.kernelReturn P (γ t))
      (Q.trace • P.kernel) 0 :=
  ((determinant_hasDerivAt U Q hzero hderiv).smul_const P.kernel).congr_of_eventuallyEq hformula

/-- Connect the computed trace to exact return on the same admitted branch.
Nonzero K is supplied by the datum. No covariance or C7 is used. -/
-- Review role: BRIDGE | TraceReturn.trace_zero_of_actual_determinant_return
theorem trace_zero_of_actual_determinant_return
    (P : ClosureProposal Kernel State) (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    (γ : ℝ → State) (hadm : ∀ᶠ t in 𝓝 (0 : ℝ), D.admitted (γ t))
    (U : ℝ → Matrix n n ℂ) (Q : Matrix n n ℂ)
    (hzero : U 0 = 1) (hderiv : HasDerivAt U Q 0)
    (hformula : ∀ᶠ t in 𝓝 (0 : ℝ),
      ReturnBalance.kernelReturn P (γ t) = (U t).det • P.kernel) : Q.trace = 0 := by
  have hbalance := (actual_determinant_return_derivative P γ U Q hzero hderiv hformula).unique
    (actual_return_hasDerivAt_zero P D B γ hadm)
  exact (smul_eq_zero.mp hbalance).resolve_right P.kernel_ne_zero

/-- The trace balance for the full coupled response in the specified block
decomposition. The off-diagonal blocks are neither discarded nor assumed zero. -/
-- Review role: BRIDGE | TraceReturn.coupled_trace_balance_of_actual_return
theorem coupled_trace_balance_of_actual_return
    {m : Type*} [Fintype m] [DecidableEq m]
    (P : ClosureProposal Kernel State) (D : P.AdmittedDomain) (branch : D.ReproductiveBranch)
    (γ : ℝ → State) (hadm : ∀ᶠ t in 𝓝 (0 : ℝ), D.admitted (γ t))
    (U : ℝ → Matrix (m ⊕ n) (m ⊕ n) ℂ)
    (A : Matrix m m ℂ) (B : Matrix m n ℂ)
    (C : Matrix n m ℂ) (Dmat : Matrix n n ℂ)
    (hzero : U 0 = 1) (hderiv : HasDerivAt U (Matrix.fromBlocks A B C Dmat) 0)
    (hformula : ∀ᶠ t in 𝓝 (0 : ℝ),
      ReturnBalance.kernelReturn P (γ t) = (U t).det • P.kernel) :
    A.trace + Dmat.trace = 0 := by
  rw [← coupled_block_trace A B C Dmat]
  exact trace_zero_of_actual_determinant_return P D branch γ hadm U _ hzero hderiv hformula

/-- Trace imbalance produces actual kernel drift arbitrarily near the return,
provided the same actual determinant-return formula has been verified. -/
-- Review role: BRIDGE | TraceReturn.kernel_drift_of_trace_ne_zero
theorem kernel_drift_of_trace_ne_zero
    (P : ClosureProposal Kernel State) (γ : ℝ → State)
    (U : ℝ → Matrix n n ℂ) (Q : Matrix n n ℂ)
    (hzero : U 0 = 1) (hderiv : HasDerivAt U Q 0)
    (hformula : ∀ᶠ t in 𝓝 (0 : ℝ),
      ReturnBalance.kernelReturn P (γ t) = (U t).det • P.kernel)
    (htrace : Q.trace ≠ 0) :
    ∃ᶠ t in 𝓝 (0 : ℝ), ReturnBalance.kernelReturn P (γ t) ≠ P.kernel := by
  by_contra h
  have heq : ∀ᶠ t in 𝓝 (0 : ℝ), ReturnBalance.kernelReturn P (γ t) = P.kernel := by
    simpa only [Filter.Frequently, not_not] using h
  have hz : HasDerivAt (fun t => ReturnBalance.kernelReturn P (γ t)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) P.kernel).congr_of_eventuallyEq heq
  have ht := (actual_determinant_return_derivative P γ U Q hzero hderiv hformula).unique hz
  exact (smul_ne_zero htrace P.kernel_ne_zero) ht

/-- The Hermitian determinant formula gives real trace balance. It does not
silently replace the conjugate-paired kernel by an oriented volume vector. -/
-- Review role: BRIDGE | TraceReturn.real_trace_zero_of_actual_hermitian_return
theorem real_trace_zero_of_actual_hermitian_return
    (P : ClosureProposal Kernel State) (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    (γ : ℝ → State) (hadm : ∀ᶠ t in 𝓝 (0 : ℝ), D.admitted (γ t))
    (U : ℝ → Matrix n n ℂ) (Q : Matrix n n ℂ)
    (hzero : U 0 = 1) (hderiv : HasDerivAt U Q 0)
    (hformula : ∀ᶠ t in 𝓝 (0 : ℝ), ReturnBalance.kernelReturn P (γ t) =
      ((U t).det * star ((U t).det)) • P.kernel) : Q.trace.re = 0 := by
  have hd := ((hermitian_determinant_hasDerivAt U Q hzero hderiv).smul_const P.kernel).congr_of_eventuallyEq hformula
  have hb := hd.unique (actual_return_hasDerivAt_zero P D B γ hadm)
  have ht := (smul_eq_zero.mp hb).resolve_right P.kernel_ne_zero
  have hr := congrArg Complex.re ht
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at hr
  linarith

end ActualReturn
end Drk.FPL.TraceReturn
