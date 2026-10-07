import SelbergZeta.L2KernelCompact
import SelbergZeta.CompactSpectrum

/-!
The spectral square-trace identity for a square-integrable scalar kernel.
The operator and its compactness are constructed from its L²-valued rows;
self-adjointness is an explicit hypothesis, and a real Hilbert eigenbasis is
then derived. Applying this to Selberg's automorphic kernels still requires the
quotient-space construction, admissibility estimates and geometric identification.
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace SelbergZeta

universe u

/-- The positive square of every L² row-kernel operator has a summable,
nonnegative spectral resolution. Compactness, symmetry and the eigenbasis are
all derived, and its trace equals the squared L² norm of the rows. -/
theorem kernel_gram_spectral_trace {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {κ : Type*} [Countable κ] (c : HilbertBasis κ ℂ E) (K : Lp E 2 μ) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ E) (eigenvalue : ι → ℝ),
      (∀ i, ((kernelAnalysis K).adjoint ∘L kernelAnalysis K) (b i) =
        (eigenvalue i : ℂ) • b i) ∧
      (∀ i, 0 ≤ eigenvalue i) ∧ HasSum eigenvalue (‖K‖ ^ 2) := by
  let T := kernelAnalysis K
  let S := T.adjoint ∘L T
  have hc : IsCompactOperator S := (kernelAnalysis_compact K).clm_comp T.adjoint
  have hs : S.IsSymmetric := by
    intro f g
    change inner ℂ (T.adjoint (T f)) g = inner ℂ f (T.adjoint (T g))
    rw [T.adjoint_inner_left, T.adjoint_inner_right]
  obtain ⟨ι, b, eigenvalue, he⟩ := exists_compact_selfAdjoint_eigenbasis S hc hs
  have hn (i : ι) : eigenvalue i = ‖T (b i)‖ ^ 2 := by
    have h := T.apply_norm_sq_eq_inner_adjoint_right (b i)
    change ‖T (b i)‖ ^ 2 = (inner ℂ (b i) (S (b i))).re at h
    rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i] at h
    simpa using h.symm
  have hnonneg (i : ι) : 0 ≤ eigenvalue i := by rw [hn]; positivity
  have henergy : (∑' i, ENNReal.ofReal (eigenvalue i)) = ENNReal.ofReal (‖K‖ ^ 2) := by
    simp_rw [hn]
    exact (hilbertSchmidtEnergy_basis_independent b c T).trans (kernelAnalysis_energy c K)
  have hfinite : (∑' i, ENNReal.ofReal (eigenvalue i)) ≠ ∞ := by
    rw [henergy]
    exact ENNReal.ofReal_ne_top
  have hsum : Summable eigenvalue := by
    simpa only [ENNReal.toReal_ofReal (hnonneg _)] using ENNReal.summable_toReal hfinite
  refine ⟨ι, b, eigenvalue, he, hnonneg, ?_⟩
  have ht := congrArg ENNReal.toReal henergy
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum,
    ENNReal.toReal_ofReal (tsum_nonneg hnonneg), ENNReal.toReal_ofReal (sq_nonneg _)] at ht
  exact ht ▸ hsum.hasSum

/-- A square-integrable self-adjoint kernel has the expected spectral square trace. -/
theorem square_integrable_kernel_spectral_trace {X : Type u} [MeasurableSpace X]
    {μ : Measure X} {κ : Type*} [Countable κ] (c : HilbertBasis κ ℂ (Lp ℂ 2 μ))
    (K : Lp (Lp ℂ 2 μ) 2 μ) (hs : (kernelAnalysis K).IsSymmetric) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)) (eigenvalue : ι → ℝ),
      (∀ i, kernelAnalysis K (b i) = (eigenvalue i : ℂ) • b i) ∧
      Summable (fun i ↦ eigenvalue i ^ 2) ∧
      (∑' i, ENNReal.ofReal (eigenvalue i ^ 2)) =
        ∫⁻ x, ENNReal.ofReal (‖K x‖ ^ 2) ∂μ := by
  obtain ⟨ι, b, eigenvalue, he⟩ := exists_compact_selfAdjoint_eigenbasis
    (kernelAnalysis K) (kernelAnalysis_compact K) hs
  have henergy := hilbertSchmidtEnergy_basis_independent c b (kernelAnalysis K)
  rw [kernelAnalysis_energy, hilbertSchmidtEnergy_eigenbasis b _ eigenvalue he] at henergy
  have hfinite : (∑' i, ENNReal.ofReal (eigenvalue i ^ 2)) ≠ ∞ := by
    rw [← henergy]
    exact ENNReal.ofReal_ne_top
  refine ⟨ι, b, eigenvalue, he, ?_, ?_⟩
  · simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal hfinite
  · exact henergy.symm.trans (l2_norm_sq_eq_lintegral K)

end SelbergZeta
