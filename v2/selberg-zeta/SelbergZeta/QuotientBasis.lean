import SelbergZeta.AutomorphicL2
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
Separable quotient Hilbert space and a countable Hilbert basis, derived from a
countably generated covering measurable space and an s-finite measure. No
countably generated quotient sigma-algebra or spectral basis is assumed.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace SelbergZeta

theorem countable_orthonormal_family {I E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [TopologicalSpace.SeparableSpace E]
    (v : I → E) (hv : Orthonormal ℂ v) : Countable I := by
  have hd : Pairwise (fun i j ↦ Disjoint (Metric.ball (v i) (1 / 2))
      (Metric.ball (v j) (1 / 2))) := by
    intro i j hij
    apply Metric.ball_disjoint_ball
    rw [dist_eq_norm]
    have h := norm_sub_sq (𝕜 := ℂ) (v i) (v j)
    rw [hv.1 i, hv.1 j, hv.2 hij] at h
    norm_num at h
    nlinarith [norm_nonneg (v i - v j)]
  exact hd.countable_of_isOpen_disjoint (fun _ ↦ Metric.isOpen_ball)
    (fun i ↦ ⟨v i, Metric.mem_ball_self (by norm_num)⟩)

universe u

variable {G : Type*} {X : Type u} [Group G] [MulAction G X] [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] (μ : Measure X) [SFinite μ] (D : Set X)

theorem quotientL2_secondCountable :
    SecondCountableTopology (Lp ℂ 2 (orbitMeasure (G := G) μ D)) := by
  letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  exact (automorphicPullback (G := G) μ D).isometry.isEmbedding.secondCountableTopology

/-- The countable input basis used in the trace construction is derived from measure theory. -/
theorem exists_countable_quotient_hilbertBasis :
    ∃ (ι : Type u) (_b : HilbertBasis ι ℂ (Lp ℂ 2 (orbitMeasure (G := G) μ D))), Countable ι := by
  letI := quotientL2_secondCountable (G := G) μ D
  obtain ⟨s, b, _⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (orbitMeasure (G := G) μ D))
  exact ⟨s, b, countable_orthonormal_family b b.orthonormal⟩

end SelbergZeta
