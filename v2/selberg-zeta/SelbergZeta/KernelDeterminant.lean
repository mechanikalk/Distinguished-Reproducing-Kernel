import SelbergZeta.CanonicalDivisor
import SelbergZeta.KernelTrace

/-!
An entire genus-one determinant is constructed from a square-integrable
self-adjoint kernel. Its eigenbasis and square-summable real eigenvalues are
derived, and the divisor of the resulting product is proved.
Application to a geometric resolvent, and identification with Selberg zeta,
are not asserted here. This is a construction relative to a derived eigenbasis;
independence from the choice of eigenbasis is a separate obligation.
-/

noncomputable section

open MeasureTheory

namespace SelbergZeta

universe u

/-- An L² self-adjoint kernel yields an entire product with its spectral divisor.
Neither a spectral basis nor square summability of its eigenvalues is assumed. -/
theorem exists_kernel_canonical_determinant {X : Type u} [MeasurableSpace X]
    {μ : Measure X} {κ : Type*} [Countable κ] (c : HilbertBasis κ ℂ (Lp ℂ 2 μ))
    (K : Lp (Lp ℂ 2 μ) 2 μ) (hs : (kernelAnalysis K).IsSymmetric) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)) (eigenvalue : ι → ℝ),
      (∀ i, kernelAnalysis K (b i) = (eigenvalue i : ℂ) • b i) ∧
      Differentiable ℂ (canonicalProduct (fun i ↦ (eigenvalue i : ℂ))) ∧
      (∀ z, canonicalProduct (fun i ↦ (eigenvalue i : ℂ)) z = 0 ↔
        ∃ i, (eigenvalue i : ℂ) * z = 1) ∧
      (∀ z, analyticOrderAt (canonicalProduct (fun i ↦ (eigenvalue i : ℂ))) z =
        {i | (eigenvalue i : ℂ) * z = 1}.encard) := by
  obtain ⟨ι, b, eigenvalue, he, hsum, _⟩ := square_integrable_kernel_spectral_trace c K hs
  have hnorm : Summable fun i ↦ ‖(eigenvalue i : ℂ)‖ ^ 2 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hsum
  exact ⟨ι, b, eigenvalue, he, differentiable_canonicalProduct _ hnorm,
    canonicalProduct_eq_zero_iff _ hnorm, canonicalProduct_analyticOrderAt _ hnorm⟩

end SelbergZeta
