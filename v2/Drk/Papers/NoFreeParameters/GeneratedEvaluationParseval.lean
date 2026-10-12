import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.Sequences

/-!
Extension of exact section-energy reproduction from a generated dense set
to its norm closure. The same evaluation operators and finite measure are
used before and after closure. A uniform operator bound supplies the scalar
dominator; the limit's energy measurability is derived from the given
energies, not from a Borel assumption on the base or vector-valued section
measurability. No spatial derivative passes through a limit.

The result applies in particular to complete real Hilbert source and value
spaces, but its scalar dominated-convergence proof only needs real normed
spaces. Neither space is required to be finite dimensional. Finite measure,
the uniform bound, and reproduction on the generated submodule remain
explicit inputs to this closure step.
-/

noncomputable section
namespace Drk.FPL.GeneratedEvaluationParseval

open MeasureTheory Filter Set
open scoped Topology

variable {X H V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Exact energy reproduction extends to every norm-closure point of the
specified generating set, including integrability of its actual energy. -/
-- Review role: MAIN | GeneratedEvaluationParseval.parseval_on_closure
theorem parseval_on_closure (μ : Measure X) [IsFiniteMeasure μ]
    (E : X → H →L[ℝ] V) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x, ‖E x‖ ≤ C) (S : Set H)
    (hInt : ∀ u ∈ S, Integrable (fun x => ‖E x u‖ ^ 2) μ)
    (hParseval : ∀ u ∈ S, (∫ x, ‖E x u‖ ^ 2 ∂μ) = ‖u‖ ^ 2)
    {u : H} (hu : u ∈ closure S) :
    Integrable (fun x => ‖E x u‖ ^ 2) μ ∧
      (∫ x, ‖E x u‖ ^ 2 ∂μ) = ‖u‖ ^ 2 := by
  obtain ⟨s, hsS, hs⟩ := mem_closure_iff_seq_limit.mp hu
  obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto s hs).exists_norm_le
  have hbound_eval (x : X) (v : H) : ‖E x v‖ ≤ C * ‖v‖ :=
    ((E x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg v))
  have hlimit (x : X) :
      Tendsto (fun n => ‖E x (s n)‖ ^ 2) atTop (𝓝 (‖E x u‖ ^ 2)) :=
    (((E x).continuous.tendsto u).comp hs).norm.pow 2
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun x => ‖E x (s n)‖ ^ 2) μ :=
    (hInt (s n) (hsS n)).aestronglyMeasurable
  have hdom (n : ℕ) (x : X) : ‖‖E x (s n)‖ ^ 2‖ ≤ (C * M) ^ 2 := by
    have h := (hbound_eval x (s n)).trans
      (mul_le_mul_of_nonneg_left (hM (s n) ⟨n, rfl⟩) hC)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖E x (s n)‖)] using
      pow_le_pow_left₀ (norm_nonneg (E x (s n))) h 2
  have hmeas_limit : AEStronglyMeasurable (fun x => ‖E x u‖ ^ 2) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop hmeas (Eventually.of_forall hlimit)
  have hint_limit : Integrable (fun x => ‖E x u‖ ^ 2) μ :=
    (integrable_const ((C * ‖u‖) ^ 2)).mono' hmeas_limit
      (Eventually.of_forall (fun x => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖E x u‖)] using
          pow_le_pow_left₀ (norm_nonneg (E x u)) (hbound_eval x u) 2))
  have h_integrals := tendsto_integral_of_dominated_convergence
    (fun _ : X => (C * M) ^ 2) hmeas (integrable_const _)
    (fun n => Eventually.of_forall (hdom n)) (Eventually.of_forall hlimit)
  have h_identity : (fun n => ∫ x, ‖E x (s n)‖ ^ 2 ∂μ) =
      (fun n => ‖s n‖ ^ 2) := funext (fun n => hParseval (s n) (hsS n))
  rw [h_identity] at h_integrals
  exact ⟨hint_limit, tendsto_nhds_unique h_integrals (hs.norm.pow 2)⟩

/-- A dense generated real submodule supplies Parseval and energy
integrability for the whole actual normed carrier under the SAME μ. -/
-- Review role: MAIN | GeneratedEvaluationParseval.parseval_of_dense_submodule
theorem parseval_of_dense_submodule (μ : Measure X) [IsFiniteMeasure μ]
    (E : X → H →L[ℝ] V) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x, ‖E x‖ ≤ C) (S : Submodule ℝ H) (hdense : Dense (S : Set H))
    (hInt : ∀ u ∈ S, Integrable (fun x => ‖E x u‖ ^ 2) μ)
    (hParseval : ∀ u ∈ S, (∫ x, ‖E x u‖ ^ 2 ∂μ) = ‖u‖ ^ 2) :
    ∀ u, Integrable (fun x => ‖E x u‖ ^ 2) μ ∧
      (∫ x, ‖E x u‖ ^ 2 ∂μ) = ‖u‖ ^ 2 :=
  fun u => parseval_on_closure μ E C hC hbound (S : Set H) hInt hParseval (hdense u)

end Drk.FPL.GeneratedEvaluationParseval
