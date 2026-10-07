import SelbergZeta.AutomorphicL2
import Mathlib.Topology.Algebra.ConstMulAction

/-!
Local bounds for automorphic lifts across fundamental-domain sides. Proper
discontinuity and a relatively compact fundamental domain give a finite overlap
bound on every compact subset of the covering space.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace SelbergZeta

variable {G X : Type*} [Group G] [Countable G] [TopologicalSpace X]
  [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X]
  [ProperlyDiscontinuousSMul G X] {μ : Measure X} [SMulInvariantMeasure G X μ]

theorem compact_automorphic_lintegral_bound {D K : Set X}
    (hD : IsFundamentalDomain G D μ) (hDc : IsCompact (closure D)) (hK : IsCompact K) :
    ∃ N : ℕ, ∀ f : X → ℝ≥0∞, (∀ (g : G) x, f (g • x) = f x) →
      ∫⁻ x in K, f x ∂μ ≤ N * ∫⁻ x in D, f x ∂μ := by
  classical
  let F := (finite_disjoint_inter_image (Γ := G) hDc hK).toFinset
  refine ⟨F.card, fun f hf ↦ ?_⟩
  rw [hD.setLIntegral_eq_tsum f K]
  have hz (g : G) (hg : g ∉ F) : K ∩ g • D = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hxK, hxD⟩
    apply hg
    change g ∈ (finite_disjoint_inter_image (Γ := G) hDc hK).toFinset
    rw [Set.Finite.mem_toFinset]
    obtain ⟨y, hy, rfl⟩ := hxD
    exact ⟨g • y, ⟨y, subset_closure hy, rfl⟩, hxK⟩
  rw [tsum_eq_sum (s := F) (fun g hg ↦ by rw [hz g hg]; simp)]
  calc
    _ ≤ ∑ g ∈ F, ∫⁻ x in g • D, f x ∂μ := by
      exact Finset.sum_le_sum (fun g _ ↦ lintegral_mono_set Set.inter_subset_right)
    _ = ∑ _g ∈ F, ∫⁻ x in D, f x ∂μ := by
      apply Finset.sum_congr rfl
      intro g _
      calc
        _ = ∫⁻ x in D, f (g • x) ∂μ :=
          ((measurePreserving_smul g μ).setLIntegral_comp_emb
            (measurableEmbedding_const_smul g) f D).symm
        _ = _ := by simp only [hf]
    _ = _ := by simp

/-- The local chart measure is bounded by a finite multiple of quotient measure. -/
theorem compact_orbitMeasure_le {D K : Set X}
    (hD : IsFundamentalDomain G D μ) (hDc : IsCompact (closure D)) (hK : IsCompact K) :
    ∃ N : ℕ, orbitMeasure (G := G) μ K ≤ (N : ℝ≥0∞) • orbitMeasure (G := G) μ D := by
  obtain ⟨N, hN⟩ := compact_automorphic_lintegral_bound hD hDc hK
  refine ⟨N, Measure.le_iff.mpr (fun A hA ↦ ?_)⟩
  have h := hN (fun x ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Quotient.mk (MulAction.orbitRel G X) x))
    (fun g x ↦ congrArg (A.indicator (fun _ ↦ (1 : ℝ≥0∞)))
      (Quotient.sound (s := MulAction.orbitRel G X) ⟨g, rfl⟩))
  have hm := hA.preimage measurable_quotient_mk''
  simpa only [orbitMeasure, Measure.map_apply measurable_quotient_mk'' hA,
    Measure.smul_apply, smul_eq_mul, ← Set.indicator_comp_right,
    lintegral_indicator hm, Function.comp_def, lintegral_one, Measure.restrict_apply_univ] using h

/-- Quotient L² functions lift to L² on every compact set, including sets that
cross any number of fundamental-domain sides. -/
theorem quotientL2_compact_lift_memLp {D K : Set X}
    (hD : IsFundamentalDomain G D μ) (hDc : IsCompact (closure D)) (hK : IsCompact K)
    (u : Lp ℂ 2 (orbitMeasure (G := G) μ D)) :
    MemLp (fun x ↦ u (Quotient.mk (MulAction.orbitRel G X) x)) 2 (μ.restrict K) := by
  obtain ⟨N, hN⟩ := compact_orbitMeasure_le hD hDc hK
  have hu := (Lp.memLp u).of_measure_le_smul (by simp : (N : ℝ≥0∞) ≠ ⊤) hN
  exact hu.comp_measurePreserving (quotient_projection_measurePreserving μ K)

end SelbergZeta
