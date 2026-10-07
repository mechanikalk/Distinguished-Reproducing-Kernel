import SelbergZeta.CompactEigenvalueBounds
import SelbergZeta.CentralizerTrace

/-!
The scalar centralizer trace identity in any Hilbert basis, and in particular
in the derived eigenbasis of a compactly embedded energy space on the quotient.
The spectral summands here are squared norms of the kernel on energy
eigenvectors. Identifying these with `|h(r_j)|²`, constructing the geometric
energy space, and evaluating every orbital integral remain separate obligations.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace SelbergZeta

theorem kernelAnalysis_trace_in_basis {Y E : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {κ ι : Type*} [Countable κ] (c : HilbertBasis κ ℂ E) (b : HilbertBasis ι ℂ E)
    (K : Lp E 2 ν) :
    HasSum (fun i ↦ ‖kernelAnalysis K (b i)‖ ^ 2) (‖K‖ ^ 2) := by
  have he := (hilbertSchmidtEnergy_basis_independent b c (kernelAnalysis K)).trans
    (kernelAnalysis_energy c K)
  have hf : hilbertSchmidtEnergy b (kernelAnalysis K) ≠ ∞ := by
    rw [he]
    exact ENNReal.ofReal_ne_top
  have hs := (hilbertSchmidtEnergy_ne_top_iff b (kernelAnalysis K)).mp hf
  have ht := congrArg ENNReal.toReal he
  rw [hilbertSchmidtEnergy, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs,
    ENNReal.toReal_ofReal (tsum_nonneg (fun _ ↦ sq_nonneg _)),
    ENNReal.toReal_ofReal (sq_nonneg _)] at ht
  exact ht ▸ hs.hasSum

universe u

variable {G : Type*} {X : Type u} [Group G] [Countable G] [MulAction G X]
    [MeasurableSpace X] [MeasurableConstSMul G X] [MeasurableSpace.CountablyGenerated X]
    (μ : Measure X) [SFinite μ] [SMulInvariantMeasure G X μ] {D : Set X}
    (hD : IsFundamentalDomain G D μ) (k : X → X → ℂ)
    (hk : IsPointPairInvariant (G := G) k)
    (hi : ∀ g : G, Integrable (fun p : X × X ↦ k p.1 p.2 * star (k (g • p.1) p.2))
      ((μ.restrict D).prod μ))
    (hs : Summable fun g : G ↦ ∫ x in D, ∫ y,
      ‖k x y * star (k (g • x) y)‖ ∂μ ∂μ)
    (hr : ∀ q, MemLp (fun r ↦ star (quotientPeriodizedKernel k hk q r)) 2
      (orbitMeasure (G := G) μ D))
    (hm : AEStronglyMeasurable (quotientKernelRows μ D k hk hr)
      (orbitMeasure (G := G) μ D))

/-- The geometric trace may be taken in any complete orthonormal basis, without
assuming that this basis diagonalizes the smoothing kernel. -/
theorem positive_convolution_centralizer_trace_in_basis {ι : Type*}
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (orbitMeasure (G := G) μ D))) :
    let hK := quotientKernelRows_memLp_of_overlap μ D k hi hs hD hk hr hm
    HasSum (fun i ↦ ((‖automorphicKernel μ D k hk hr hK (b i)‖ ^ 2 : ℝ) : ℂ))
      (∑' cls : ConjClasses G,
        ∫ x in subgroupDomain (Subgroup.centralizer {Quotient.out cls}) D,
          kernelComp μ k (kernelAdjoint k) x (Quotient.out cls • x) ∂μ) := by
  let hK := quotientKernelRows_memLp_of_overlap μ D k hi hs hD hk hr hm
  let K := hK.toLp (quotientKernelRows μ D k hk hr)
  let T := automorphicKernel μ D k hk hr hK
  obtain ⟨κ, c, hκ⟩ := exists_countable_quotient_hilbertBasis (G := G) μ D
  letI : Countable κ := hκ
  obtain ⟨η, d, ev, he, _, _, ht⟩ :=
    positive_convolution_centralizer_trace μ hD k hk hi hs hr hm
  have hev (i : η) : ‖T (d i)‖ ^ 2 = ev i := by
    have hn := T.apply_norm_sq_eq_inner_adjoint_right (d i)
    change ‖T (d i)‖ ^ 2 = (inner ℂ (d i) ((T.adjoint ∘L T) (d i))).re at hn
    rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K, d.orthonormal.1 i] at hn
    simpa using hn
  have hd := Complex.hasSum_ofReal.mpr (kernelAnalysis_trace_in_basis c d K)
  have hb := Complex.hasSum_ofReal.mpr (kernelAnalysis_trace_in_basis c b K)
  have hdt : HasSum (fun i ↦ ((‖T (d i)‖ ^ 2 : ℝ) : ℂ))
      ((‖K‖ ^ 2 : ℝ) : ℂ) := hd
  simp only [hev] at hdt
  have hv := hdt.unique ht
  rw [hv] at hb
  exact hb

/-- A compact energy inclusion on the actual quotient supplies the spectral
basis for the scalar positive-convolution trace. The geometric inclusion and
the spherical multiplier are not postulated as completed theorems. -/
theorem energy_quotient_centralizer_trace {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (j : V →L[ℂ] Lp ℂ 2 (orbitMeasure (G := G) μ D)) (hd : DenseRange j)
    (hc : IsCompactOperator j) (hj : ∀ v : V, ‖j v‖ ≤ ‖v‖) :
    let hK := quotientKernelRows_memLp_of_overlap μ D k hi hs hD hk hr hm
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ (Lp ℂ 2 (orbitMeasure (G := G) μ D)))
      (eigenvalue : ι → ℝ),
      Countable ι ∧
      (∀ M : ℝ, {i | eigenvalue i ≤ M}.Finite) ∧
      (∀ i, 0 ≤ eigenvalue i) ∧
      (∀ i, ∃ hmem : b i ∈ (energyOperator j hd 1).domain,
        energyOperator j hd 1 ⟨b i, hmem⟩ = (eigenvalue i : ℂ) • b i) ∧
      HasSum (fun i ↦ ((‖automorphicKernel μ D k hk hr hK (b i)‖ ^ 2 : ℝ) : ℂ))
        (∑' cls : ConjClasses G,
          ∫ x in subgroupDomain (Subgroup.centralizer {Quotient.out cls}) D,
            kernelComp μ k (kernelAdjoint k) x (Quotient.out cls • x) ∂μ) := by
  obtain ⟨ι, b, ev, hn, he⟩ := energyOperator_eigenbasis j hd hc hj
  letI := quotientL2_secondCountable (G := G) μ D
  exact ⟨ι, b, ev, countable_orthonormal_family b b.orthonormal,
    energyOperator_finite_below j hd hc b b.orthonormal ev hn he, hn, he,
    positive_convolution_centralizer_trace_in_basis μ hD k hk hi hs hr hm b⟩

end SelbergZeta
