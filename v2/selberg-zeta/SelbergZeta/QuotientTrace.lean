import SelbergZeta.QuotientKernel
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
The spectral trace of the constructed automorphic kernel's positive square is
the double integral of its actual periodized kernel over the fundamental domain.
The spectral basis, nonnegativity and summability are derived. The countable
input Hilbert basis and the explicit L² row hypotheses are supplied.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace SelbergZeta

theorem lp_norm_sq_eq_integral {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} (f : Lp E 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp f).1).mp (Lp.memLp f)
  have h := l2_norm_sq_eq_lintegral f
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (fun x ↦ sq_nonneg ‖f x‖))] at h
  have ht := congrArg ENNReal.toReal h
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg (fun x ↦ sq_nonneg ‖f x‖))] using ht

theorem memLp_toLp_norm_sq {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {f : X → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [lp_norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

universe u

variable {G : Type*} {X : Type u} [Group G] [MulAction G X] [MeasurableSpace X]
    (μ : Measure X) (D : Set X) (k : X → X → ℂ) (hk : IsPointPairInvariant (G := G) k)
    (hr : ∀ q, MemLp (fun r ↦ star (quotientPeriodizedKernel k hk q r)) 2
      (orbitMeasure (G := G) μ D))

theorem quotientKernelRows_norm_sq (x : X) :
    ‖quotientKernelRows μ D k hk hr (Quotient.mk _ x)‖ ^ 2 =
      ∫ y in D, ‖periodizedKernel (G := G) k x y‖ ^ 2 ∂μ := by
  have hi := (memLp_two_iff_integrable_sq_norm (hr (Quotient.mk _ x)).1).mp
    (hr (Quotient.mk _ x))
  simp only [norm_star] at hi
  calc
    _ = ∫ r, ‖quotientPeriodizedKernel k hk (Quotient.mk _ x) r‖ ^ 2
        ∂orbitMeasure (G := G) μ D := by
      simpa only [quotientKernelRows, norm_star] using memLp_toLp_norm_sq (hr (Quotient.mk _ x))
    _ = _ := integral_map measurable_quotient_mk''.aemeasurable hi.1

variable (hK : MemLp (quotientKernelRows μ D k hk hr) 2 (orbitMeasure (G := G) μ D))

theorem quotientKernel_energy_domain :
    ‖hK.toLp (quotientKernelRows μ D k hk hr)‖ ^ 2 =
      ∫ x in D, ∫ y in D, ‖periodizedKernel (G := G) k x y‖ ^ 2 ∂μ ∂μ := by
  have hi := (memLp_two_iff_integrable_sq_norm hK.1).mp hK
  calc
    _ = ∫ q, ‖quotientKernelRows μ D k hk hr q‖ ^ 2 ∂orbitMeasure (G := G) μ D :=
      memLp_toLp_norm_sq hK
    _ = ∫ x in D, ‖quotientKernelRows μ D k hk hr (Quotient.mk _ x)‖ ^ 2 ∂μ :=
      integral_map measurable_quotient_mk''.aemeasurable hi.1
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall
      (quotientKernelRows_norm_sq μ D k hk hr))

/-- A genuine spectral-to-geometric identity for the constructed quotient operator. -/
theorem automorphicKernel_gram_trace_domain {κ : Type*} [Countable κ]
    (c : HilbertBasis κ ℂ (Lp ℂ 2 (orbitMeasure (G := G) μ D))) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ (Lp ℂ 2 (orbitMeasure (G := G) μ D)))
      (eigenvalue : ι → ℝ),
      (∀ i, ((automorphicKernel μ D k hk hr hK).adjoint ∘L
        automorphicKernel μ D k hk hr hK) (b i) = (eigenvalue i : ℂ) • b i) ∧
      (∀ i, 0 ≤ eigenvalue i) ∧
      HasSum eigenvalue (∫ x in D, ∫ y in D,
        ‖periodizedKernel (G := G) k x y‖ ^ 2 ∂μ ∂μ) := by
  obtain ⟨ι, b, eigenvalue, he, hn, hsum⟩ :=
    kernel_gram_spectral_trace c (hK.toLp (quotientKernelRows μ D k hk hr))
  rw [quotientKernel_energy_domain μ D k hk hr hK] at hsum
  exact ⟨ι, b, eigenvalue, he, hn, hsum⟩

end SelbergZeta
