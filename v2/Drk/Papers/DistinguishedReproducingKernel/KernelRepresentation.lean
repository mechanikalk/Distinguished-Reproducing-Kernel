-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Drk.Papers.DistinguishedReproducingKernel.Analytic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
An existence improvement over a supplied isometric integral representation:
Hilbert-basis coefficients give an integrable counting-measure representation,
and its kernel return is independent of the basis.

This is an integral on basis indices. It does not identify those indices with
the DRK whole state, construct the pair-valued action, or produce a boundary.
In particular positivity/RKHS realization remains a conditional DRK hypothesis.
-/

noncomputable section
namespace Drk.DRK.KernelRepresentation

open MeasureTheory
open scoped InnerProductSpace

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]

-- Review role: SUPPORT | KernelRepresentation.integrand
def integrand {ι : Type*} (b : HilbertBasis ι ℂ H) (z w : X) (i : ι) : ℂ :=
  ⟪RKHS.kerFun H z 1, b i⟫_ℂ * ⟪b i, RKHS.kerFun H w 1⟫_ℂ

-- Review role: SUPPORT | KernelRepresentation.basis_integrand_integrable
theorem basis_integrand_integrable {ι : Type*}
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (b : HilbertBasis ι ℂ H) (z w : X) :
    Integrable (integrand b z w) Measure.count := by
  apply integrable_count_iff.mpr
  exact (b.summable_inner_mul_inner (RKHS.kerFun H z 1) (RKHS.kerFun H w 1)).norm

-- Review role: SUPPORT | KernelRepresentation.basis_integral_returns_kernel
theorem basis_integral_returns_kernel {ι : Type*}
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (b : HilbertBasis ι ℂ H) (z w : X) :
    (∫ i, integrand b z w i ∂Measure.count) = RKHS.kernel H z w 1 := by
  have hsum : (∫ i, integrand b z w i ∂Measure.count) = ∑' i, integrand b z w i := by
    simpa only [integral_dirac] using
      (integral_sum_measure (μ := fun i : ι => Measure.dirac i)
        (basis_integrand_integrable b z w))
  rw [hsum]
  change (∑' i, ⟪RKHS.kerFun H z 1, b i⟫_ℂ *
    ⟪b i, RKHS.kerFun H w 1⟫_ℂ) = _
  rw [b.tsum_inner_mul_inner, RKHS.kerFun_inner, RKHS.kerFun_apply]
  simp

/-- Two Hilbert-basis presentations return the same kernel, without choosing a preferred basis. -/
-- Review role: BRIDGE | KernelRepresentation.basis_independent
theorem basis_independent {ι κ : Type*}
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H) (z w : X) :
    (∫ i, integrand b z w i ∂Measure.count) =
      ∫ j, integrand c z w j ∂Measure.count :=
  (basis_integral_returns_kernel b z w).trans (basis_integral_returns_kernel c z w).symm

/-- Existence of a summation/integral presentation requires no supplied J or measure density.
The Borel structure here is the one supplied by the Hilbert norm topology. -/
-- Review role: BRIDGE | KernelRepresentation.exists_counting_representation
theorem exists_counting_representation [MeasurableSpace H] [BorelSpace H] :
    ∃ (s : Set H) (b : HilbertBasis s ℂ H), ∀ z w : X,
      Integrable (integrand b z w) Measure.count ∧
        (∫ i, integrand b z w i ∂Measure.count) = RKHS.kernel H z w 1 := by
  obtain ⟨s, b, _⟩ := exists_hilbertBasis ℂ H
  exact ⟨s, b, fun z w =>
    ⟨basis_integrand_integrable b z w, basis_integral_returns_kernel b z w⟩⟩

/-- A positive kernel supplies its own Hilbert space; the basis integral then exists.
Neither an integral density nor a linear isometry into an externally given L² space is input. -/
-- Review role: BRIDGE | KernelRepresentation.generated_counting_representation
theorem generated_counting_representation
    (K : Matrix X X (ℂ →L[ℂ] ℂ)) [Fact K.PosSemidef] :
    letI : MeasurableSpace (RKHS.OfKernel K) := borel (RKHS.OfKernel K)
    ∃ (s : Set (RKHS.OfKernel K)) (b : HilbertBasis s ℂ (RKHS.OfKernel K)),
      ∀ z w : X, Integrable (integrand b z w) Measure.count ∧
        (∫ i, integrand b z w i ∂Measure.count) = K z w 1 := by
  letI : MeasurableSpace (RKHS.OfKernel K) := borel (RKHS.OfKernel K)
  letI : BorelSpace (RKHS.OfKernel K) := ⟨rfl⟩
  obtain ⟨s, b, hb⟩ := exists_counting_representation (X := X) (H := RKHS.OfKernel K)
  refine ⟨s, b, fun z w => ?_⟩
  simpa only [RKHS.OfKernel.kernel_ofKernel] using hb z w

end Drk.DRK.KernelRepresentation
