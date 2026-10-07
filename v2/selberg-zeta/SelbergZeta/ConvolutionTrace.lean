import SelbergZeta.ConvolutionPeriodization
import SelbergZeta.QuotientTrace

/-!
A scalar positive-convolution trace formula on a measured group quotient.
The positive spectral trace is identified with the actual conjugacy-class sum
of the covering-space convolution. A single absolute overlap bound justifies
the Fubini, periodization and conjugacy regrouping steps. This is not yet the
explicit hyperbolic trace formula: orbital integrals, the Laplace transform,
geometric admissibility estimates and general representation weights remain.
-/

noncomputable section

open MeasureTheory

namespace SelbergZeta

theorem ae_summable_section_integrals {I X Y : Type*} [Countable I]
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    [SFinite μ] [SFinite ν] (f : I → X × Y → ℂ)
    (hi : ∀ i, Integrable (f i) (μ.prod ν))
    (hs : Summable fun i ↦ ∫ x, ∫ y, ‖f i (x, y)‖ ∂ν ∂μ) :
    ∀ᵐ x ∂μ, (∀ i, Integrable (fun y ↦ f i (x, y)) ν) ∧
      Summable (fun i ↦ ∫ y, ‖f i (x, y)‖ ∂ν) := by
  have hn (i : I) (x : X) : 0 ≤ ∫ y, ‖f i (x, y)‖ ∂ν :=
    integral_nonneg (fun y ↦ norm_nonneg _)
  have hsn : Summable fun i ↦ ∫ x, ‖∫ y, ‖f i (x, y)‖ ∂ν‖ ∂μ := by
    simpa only [Real.norm_of_nonneg (hn _ _)] using hs
  have ha := ae_summable_norm_of_integral μ (fun i x ↦ ∫ y, ‖f i (x, y)‖ ∂ν)
    (fun i ↦ (hi i).integral_norm_prod_left) hsn
  filter_upwards [ae_all_iff.mpr (fun i ↦ (hi i).prod_right_ae),
    ha] with x hx hsx
  exact ⟨hx, by simpa only [Real.norm_of_nonneg (hn _ _)] using hsx⟩

universe u

variable {G : Type*} {X : Type u} [Group G] [Countable G] [MulAction G X] [MeasurableSpace X]

theorem scalar_diagonal_eq_conjugacy_sum (μ : Measure X) (D : Set X) (q : X → X → ℂ)
    (hi : ∀ g : G, IntegrableOn (fun x ↦ q x (g • x)) D μ)
    (hs : Summable fun g : G ↦ ∫ x in D, ‖q x (g • x)‖ ∂μ) :
    (∫ x in D, periodizedKernel (G := G) q x x ∂μ) =
      ∑' c : ConjClasses G, conjugacyOrbitalSum μ D q c := by
  change (∫ x in D, ∑' g : G, q x (g • x) ∂μ) = _
  rw [← integral_tsum_of_summable_integral_norm hi hs]
  have hsum : Summable (fun g : G ↦ ∫ x in D, q x (g • x) ∂μ) :=
    hs.of_norm_bounded (fun g ↦ norm_integral_le_integral_norm _)
  exact (hsum.hasSum.tsum_fiberwise (ConjClasses.mk : G → ConjClasses G)).tsum_eq.symm

variable (μ : Measure X) [SFinite μ] (D : Set X) (k : X → X → ℂ)
    (hi : ∀ g : G, Integrable (fun p : X × X ↦ k p.1 p.2 * star (k (g • p.1) p.2))
      ((μ.restrict D).prod μ))
    (hs : Summable fun g : G ↦ ∫ x in D, ∫ y,
      ‖k x y * star (k (g • x) y)‖ ∂μ ∂μ)

include hi

omit [Countable G] in
theorem positive_convolution_integrable_diagonal (g : G) :
    IntegrableOn (fun x ↦ kernelComp μ k (kernelAdjoint k) x (g • x)) D μ :=
  (hi g).integral_prod_left

include hs

omit [Countable G] in
theorem positive_convolution_summable_diagonal :
    Summable fun g : G ↦ ∫ x in D,
      ‖kernelComp μ k (kernelAdjoint k) x (g • x)‖ ∂μ := by
  apply hs.of_nonneg_of_le (fun g ↦ integral_nonneg (fun x ↦ norm_nonneg _))
  intro g
  exact integral_mono (positive_convolution_integrable_diagonal μ D k hi g).norm
    (hi g).integral_norm_prod_left (fun x ↦ norm_integral_le_integral_norm _)

variable [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ]

/-- The scalar positive-convolution trace formula, with its spectral side derived
from the quotient operator and its geometric side indexed by actual conjugacy classes. -/
theorem positive_convolution_trace_formula (hD : IsFundamentalDomain G D μ)
    (hk : IsPointPairInvariant (G := G) k)
    (hr : ∀ q, MemLp (fun r ↦ star (quotientPeriodizedKernel k hk q r)) 2
      (orbitMeasure (G := G) μ D))
    (hK : MemLp (quotientKernelRows μ D k hk hr) 2 (orbitMeasure (G := G) μ D))
    {κ : Type*} [Countable κ]
    (c : HilbertBasis κ ℂ (Lp ℂ 2 (orbitMeasure (G := G) μ D))) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ (Lp ℂ 2 (orbitMeasure (G := G) μ D)))
      (eigenvalue : ι → ℝ),
      (∀ i, ((automorphicKernel μ D k hk hr hK).adjoint ∘L
        automorphicKernel μ D k hk hr hK) (b i) = (eigenvalue i : ℂ) • b i) ∧
      (∀ i, 0 ≤ eigenvalue i) ∧
      HasSum (fun i ↦ (eigenvalue i : ℂ))
        (∑' cls : ConjClasses G,
          conjugacyOrbitalSum μ D (kernelComp μ k (kernelAdjoint k)) cls) := by
  have ha := ae_summable_section_integrals (μ.restrict D) μ
    (fun (g : G) (p : X × X) ↦ k p.1 p.2 * star (k (g • p.1) p.2)) hi hs
  have htrace : ((∫ x in D, ∫ y in D,
      ‖periodizedKernel (G := G) k x y‖ ^ 2 ∂μ ∂μ : ℝ) : ℂ) =
      ∫ x in D, periodizedKernel (G := G) (kernelComp μ k (kernelAdjoint k)) x x ∂μ := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [ha] with x hx
    rw [periodized_positive_convolution_diagonal μ hD k hk x hx.1 hx.2,
      integral_complex_ofReal]
  obtain ⟨ι, b, eigenvalue, he, hn, hsum⟩ :=
    automorphicKernel_gram_trace_domain μ D k hk hr hK c
  have hc : HasSum (fun i ↦ (eigenvalue i : ℂ))
      ((∫ x in D, ∫ y in D, ‖periodizedKernel (G := G) k x y‖ ^ 2 ∂μ ∂μ : ℝ) : ℂ) :=
    Complex.hasSum_ofReal.mpr hsum
  rw [htrace, scalar_diagonal_eq_conjugacy_sum μ D _
    (positive_convolution_integrable_diagonal μ D k hi)
    (positive_convolution_summable_diagonal μ D k hi hs)] at hc
  exact ⟨ι, b, eigenvalue, he, hn, hc⟩

end SelbergZeta
