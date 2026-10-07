import SelbergZeta.CentralizerOrbit
import SelbergZeta.ConvolutionEnergy
import SelbergZeta.QuotientBasis
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
The scalar positive-convolution trace formula with centralizer orbital integrals.
Absolute geometric bounds imply integrability on the constructed centralizer
domains. The input Hilbert basis is obtained from the covering measure space.
This theorem retains explicit kernel admissibility hypotheses and does not yet
evaluate hyperbolic orbital integrals or identify Laplace spectral parameters.
-/

noncomputable section

open MeasureTheory Set
open scoped Pointwise

namespace SelbergZeta

universe u

variable {G : Type*} {X : Type u} [Group G] [Countable G] [MulAction G X]
    [MeasurableSpace X] [MeasurableConstSMul G X]
    (μ : Measure X) [SMulInvariantMeasure G X μ] {D : Set X}

/-- Global absolute diagonal control implies integrability of each orbital integral. -/
theorem centralizer_orbital_integrable (k : X → X → ℂ)
    (hk : IsPointPairInvariant (G := G) k) (a : G)
    (hi : ∀ g : G, IntegrableOn (fun x ↦ k x (g • x)) D μ)
    (hs : Summable fun g : G ↦ ∫ x in D, ‖k x (g • x)‖ ∂μ) :
    IntegrableOn (fun x ↦ k x (a • x)) (subgroupDomain (Subgroup.centralizer {a}) D) μ := by
  have he (r : G) (x : X) : k (r • x) (a • (r • x)) = k x ((r⁻¹ * a * r) • x) := by
    simpa only [mul_smul, smul_inv_smul] using hk r x ((r⁻¹ * a * r) • x)
  have hpiece (q : Quotient (QuotientGroup.rightRel (Subgroup.centralizer {a}))) :
      IntegrableOn (fun x ↦ k x (a • x)) (q.out • D) μ := by
    rw [← image_smul]
    apply ((measurePreserving_smul q.out μ).integrableOn_image
      (measurableEmbedding_const_smul q.out)).mpr
    change IntegrableOn (fun x ↦ k (q.out • x) (a • (q.out • x))) D μ
    simpa only [he] using hi (q.out⁻¹ * a * q.out)
  have hsum := hs.comp_injective (Subtype.val_injective.comp (centralizerConjugacyEquiv a).injective)
  change Summable (fun q ↦ ∫ x in D, ‖k x ((centralizerConjugacyEquiv a q : G) • x)‖ ∂μ) at hsum
  simp only [centralizerConjugacyEquiv_apply] at hsum
  apply integrableOn_iUnion_of_summable_integral_norm hpiece
  apply hsum.congr
  intro q
  have h := (measurePreserving_smul q.out μ).setIntegral_image_emb
    (measurableEmbedding_const_smul q.out) (fun x ↦ ‖k x (a • x)‖) D
  simpa only [image_smul, he] using h.symm

theorem conjugacyOrbitalSum_eq_centralizer_integral_of_absolute
    (hD : IsFundamentalDomain G D μ) (k : X → X → ℂ)
    (hk : IsPointPairInvariant (G := G) k) (a : G)
    (hi : ∀ g : G, IntegrableOn (fun x ↦ k x (g • x)) D μ)
    (hs : Summable fun g : G ↦ ∫ x in D, ‖k x (g • x)‖ ∂μ) :
    conjugacyOrbitalSum μ D k (ConjClasses.mk a) =
      ∫ x in subgroupDomain (Subgroup.centralizer {a}) D, k x (a • x) ∂μ :=
  conjugacyOrbitalSum_eq_centralizer_integral μ hD k hk a
    (centralizer_orbital_integrable μ k hk a hi hs)

/-- The orbital integral series is absolutely convergent, not merely a totalized sum. -/
theorem summable_norm_centralizer_orbital_integrals
    (hD : IsFundamentalDomain G D μ) (k : X → X → ℂ)
    (hk : IsPointPairInvariant (G := G) k)
    (hi : ∀ g : G, IntegrableOn (fun x ↦ k x (g • x)) D μ)
    (hs : Summable fun g : G ↦ ∫ x in D, ‖k x (g • x)‖ ∂μ) :
    Summable (fun cls : ConjClasses G ↦
      ‖∫ x in subgroupDomain (Subgroup.centralizer {Quotient.out cls}) D,
        k x (Quotient.out cls • x) ∂μ‖) := by
  have hf : Summable (fun g : G ↦ ∫ x in D, k x (g • x) ∂μ) :=
    hs.of_norm_bounded (fun g ↦ norm_integral_le_integral_norm _)
  have hc : Summable (fun cls : ConjClasses G ↦ conjugacyOrbitalSum μ D k cls) :=
    (hf.hasSum.tsum_fiberwise (ConjClasses.mk : G → ConjClasses G)).summable
  apply hc.norm.congr
  intro cls
  apply congrArg norm
  have ht := conjugacyOrbitalSum_eq_centralizer_integral_of_absolute μ hD k hk
    (Quotient.out cls) hi hs
  have hrep : ConjClasses.mk (Quotient.out cls) = cls := Quotient.out_eq cls
  simpa only [hrep] using ht

variable [SFinite μ] [MeasurableSpace.CountablyGenerated X]

/-- The scalar trace formula for positive convolutions, with all spectral bases
and centralizer domains constructed and all exchanges justified by absolute bounds. -/
theorem positive_convolution_centralizer_trace (hD : IsFundamentalDomain G D μ)
    (k : X → X → ℂ) (hk : IsPointPairInvariant (G := G) k)
    (hi : ∀ g : G, Integrable (fun p : X × X ↦ k p.1 p.2 * star (k (g • p.1) p.2))
      ((μ.restrict D).prod μ))
    (hs : Summable fun g : G ↦ ∫ x in D, ∫ y,
      ‖k x y * star (k (g • x) y)‖ ∂μ ∂μ)
    (hr : ∀ q, MemLp (fun r ↦ star (quotientPeriodizedKernel k hk q r)) 2
      (orbitMeasure (G := G) μ D))
    (hm : AEStronglyMeasurable (quotientKernelRows μ D k hk hr)
      (orbitMeasure (G := G) μ D)) :
    let hK := quotientKernelRows_memLp_of_overlap μ D k hi hs hD hk hr hm
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ (Lp ℂ 2 (orbitMeasure (G := G) μ D)))
      (eigenvalue : ι → ℝ),
      (∀ i, ((automorphicKernel μ D k hk hr hK).adjoint ∘L
        automorphicKernel μ D k hk hr hK) (b i) = (eigenvalue i : ℂ) • b i) ∧
      (∀ i, 0 ≤ eigenvalue i) ∧
      Summable (fun cls : ConjClasses G ↦
        ‖∫ x in subgroupDomain (Subgroup.centralizer {Quotient.out cls}) D,
          kernelComp μ k (kernelAdjoint k) x (Quotient.out cls • x) ∂μ‖) ∧
      HasSum (fun i ↦ (eigenvalue i : ℂ))
        (∑' cls : ConjClasses G,
          ∫ x in subgroupDomain (Subgroup.centralizer {Quotient.out cls}) D,
            kernelComp μ k (kernelAdjoint k) x (Quotient.out cls • x) ∂μ) := by
  let hK := quotientKernelRows_memLp_of_overlap μ D k hi hs hD hk hr hm
  obtain ⟨κ, c, hκ⟩ := exists_countable_quotient_hilbertBasis (G := G) μ D
  letI : Countable κ := hκ
  obtain ⟨ι, b, eigenvalue, he, hn, hsum⟩ :=
    positive_convolution_trace_formula μ D k hi hs hD hk hr hK c
  have hq := kernelComp_invariant μ hk (kernelAdjoint_invariant hk)
  have heq : (∑' cls : ConjClasses G, conjugacyOrbitalSum μ D
      (kernelComp μ k (kernelAdjoint k)) cls) =
      ∑' cls : ConjClasses G,
        ∫ x in subgroupDomain (Subgroup.centralizer {Quotient.out cls}) D,
          kernelComp μ k (kernelAdjoint k) x (Quotient.out cls • x) ∂μ := by
    apply tsum_congr
    intro cls
    have hrep : ConjClasses.mk (Quotient.out cls) = cls := Quotient.out_eq cls
    have ht := conjugacyOrbitalSum_eq_centralizer_integral_of_absolute μ hD _ hq
      (Quotient.out cls)
      (positive_convolution_integrable_diagonal μ D k hi)
      (positive_convolution_summable_diagonal μ D k hi hs)
    simpa only [hrep] using ht
  exact ⟨ι, b, eigenvalue, he, hn,
    summable_norm_centralizer_orbital_integrals μ hD _ hq
      (positive_convolution_integrable_diagonal μ D k hi)
      (positive_convolution_summable_diagonal μ D k hi hs), heq ▸ hsum⟩

end SelbergZeta
