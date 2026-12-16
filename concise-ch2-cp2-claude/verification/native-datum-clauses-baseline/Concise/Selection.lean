import Drk.Papers.NoFreeParameters.QuadraticCommutatorSelection

/-!
# The manuscript's trace-shifted nonsingularity lemma

Source: `papers/no-free-parameters/revisions/2026-10-19-fixed-point-law/main.tex`,
appendix `app:dimension`, lemma beginning at line 1400. The statement assumes
a complex square matrix A and a nonzero complex scalar κ satisfying
(A + trace(A) I)² = κ I. It does not require κ to be negative, A to be skew,
trace balance, a dimension lower bound, or an independently supplied inverse.

The imported proof derives an idempotent of trace -1/2 from a hypothetical
null vector and contradicts the complex projection trace/rank theorem. The
pair-carrier corollary is the following paragraph of the same appendix. Its
application to an arbitrary geometric realization still needs the actual
generator identified with the displayed trace-corrected pair construction.
-/

noncomputable section
namespace Concise.Selection

open Drk.FPL Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The exact appendix lemma, valid in every finite complex dimension. -/
theorem nonsingular_of_trace_shifted_quadratic (A : Matrix n n ℂ) (κ : ℂ)
    (hκ : κ ≠ 0)
    (hquad : (A + A.trace • (1 : Matrix n n ℂ)) ^ 2 = κ • 1) :
    A.det ≠ 0 :=
  QuadraticCommutatorSelection.det_ne_zero_of_shifted_quadratic A κ hκ
    (by simpa only [pow_two] using hquad)

/-- Nonsingularity supplies an actual two-sided matrix inverse. -/
theorem inverse_of_trace_shifted_quadratic (A : Matrix n n ℂ) (κ : ℂ)
    (hκ : κ ≠ 0)
    (hquad : (A + A.trace • (1 : Matrix n n ℂ)) ^ 2 = κ • 1) :
    A * A⁻¹ = 1 ∧ A⁻¹ * A = 1 := by
  have hdet := nonsingular_of_trace_shifted_quadratic A κ hκ hquad
  exact ⟨Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet),
    Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet)⟩

/-- For A = uvᴴ-vuᴴ and Q = A+trace(A)I, the same quadratic forces the
two defining vectors to span the complete tangent carrier. No independent
pair-spanning or trace-balance premise is present. -/
theorem pair_carrier_exhaustion (u v : n → ℂ) (κ : ℂ) (hκ : κ ≠ 0)
    (hquad : CommutatorSelection.tangentGenerator u v ^ 2 = κ • 1) :
    Submodule.span ℂ (Set.range ![u, v]) = ⊤ := by
  have hdet := nonsingular_of_trace_shifted_quadratic
    (CommutatorSelection.pairBlock u v) κ hκ hquad
  apply top_unique
  intro x _
  have hx : (CommutatorSelection.pairBlock u v).mulVec
      ((CommutatorSelection.pairBlock u v)⁻¹.mulVec x) = x := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  rw [← hx]
  exact CommutatorSelection.pairBlock_image_mem u v _

/-- The bound belongs to the trace-corrected single-pair constructor.
It does not itself exclude dimensions zero or one. -/
theorem pair_dimension_bound (u v : n → ℂ) (κ : ℂ) (hκ : κ ≠ 0)
    (hquad : CommutatorSelection.tangentGenerator u v ^ 2 = κ • 1) :
    Fintype.card n ≤ 2 :=
  QuadraticCommutatorSelection.dimension_le_two u v κ hκ
    (by simpa only [pow_two] using hquad)

end Concise.Selection
