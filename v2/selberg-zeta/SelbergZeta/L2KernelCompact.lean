import SelbergZeta.L2Kernel
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Analysis.Normed.Operator.Compact
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
Square-integrable kernel row operators are compact. The proof approximates their
rows in L² by simple functions, factors each approximating operator through a
finite-dimensional subspace, and passes to the operator-norm limit.
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace SelbergZeta

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem kernelAnalysis_sub (K L : Lp E 2 μ) :
    kernelAnalysis (K - L) = kernelAnalysis K - kernelAnalysis L := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [kernelAnalysis_apply_ae (K - L) f, kernelAnalysis_apply_ae K f,
    kernelAnalysis_apply_ae L f, Lp.coeFn_sub K L,
    Lp.coeFn_sub (kernelAnalysis K f) (kernelAnalysis L f)] with x h hK hL hsub hdiff
  simp only [ContinuousLinearMap.sub_apply, h, hsub, Pi.sub_apply, inner_sub_left,
    hdiff, hK, hL]

theorem kernelAnalysis_lipschitz : LipschitzWith 1 (kernelAnalysis (E := E) (μ := μ)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro K L
  simpa only [dist_eq_norm, ← kernelAnalysis_sub, NNReal.coe_one, one_mul] using
    kernelAnalysis_norm_le (K - L)

/-- Finite-dimensional row range implies compactness. -/
theorem kernelAnalysis_compact_of_rows_mem (K : Lp E 2 μ) (W : Submodule ℂ E)
    [FiniteDimensional ℂ W] (hW : ∀ᵐ x ∂μ, K x ∈ W) :
    IsCompactOperator (kernelAnalysis K) := by
  have heq : kernelAnalysis K =
      ((kernelAnalysis K).comp W.subtypeL).comp W.orthogonalProjection := by
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    filter_upwards [hW, kernelAnalysis_apply_ae K f,
      kernelAnalysis_apply_ae K (W.orthogonalProjection f : E)] with x hx h1 h2
    change (kernelAnalysis K f) x =
      (kernelAnalysis K (W.orthogonalProjection f : E)) x
    rw [h1, h2]
    exact (W.inner_orthogonalProjection_eq_of_mem_left ⟨K x, hx⟩ f).symm
  rw [heq]
  exact (isCompactOperator_of_locallyCompactSpace_dom W.orthogonalProjection).clm_comp
    ((kernelAnalysis K).comp W.subtypeL)

/-- Simple row functions give compact operators. -/
theorem kernelAnalysis_compact_simple (K : Lp.simpleFunc E 2 μ) :
    IsCompactOperator (kernelAnalysis (K : Lp E 2 μ)) := by
  let W := Submodule.span ℂ (Set.range (Lp.simpleFunc.toSimpleFunc K))
  letI : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ
    (Lp.simpleFunc.toSimpleFunc K).finite_range
  apply kernelAnalysis_compact_of_rows_mem (K : Lp E 2 μ) W
  filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun K] with x hx
  rw [← hx]
  exact Submodule.subset_span ⟨x, rfl⟩

/-- Every L² row kernel defines a compact operator; no compactness is assumed. -/
theorem kernelAnalysis_compact (K : Lp E 2 μ) :
    IsCompactOperator (kernelAnalysis K) := by
  exact (Lp.simpleFunc.denseRange (E := E) (μ := μ) (p := 2) (by norm_num)).induction_on
    (p := fun L : Lp E 2 μ ↦ IsCompactOperator (kernelAnalysis L)) K
    (isClosed_setOf_isCompactOperator.preimage kernelAnalysis_lipschitz.continuous)
    kernelAnalysis_compact_simple

end SelbergZeta
