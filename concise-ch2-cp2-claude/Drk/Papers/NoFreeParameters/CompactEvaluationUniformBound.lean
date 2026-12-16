import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Compact

/-!
A uniform bound for the SAME evaluation family follows from continuity
of each actual section energy on a compact base. Banach--Steinhaus uses
completeness of the source carrier; neither source nor value space needs
to be finite dimensional. No operator-norm continuity of the family,
choice of value frame, or continuity of a separately specified trace is
assumed. This is a boundedness calculation, not a scalar-field selection
or a finite-carrier conclusion by itself.
-/

noncomputable section
namespace Drk.FPL.CompactEvaluationUniformBound

variable {X H V : Type*} [TopologicalSpace X]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The nonnegative norm is recovered continuously from its actual square. -/
-- Review role: BRIDGE | CompactEvaluationUniformBound.norm_continuous_of_energy
theorem norm_continuous_of_energy (E : X → H →L[ℝ] V)
    (henergy : ∀ u, Continuous (fun x => ‖E x u‖ ^ 2)) (u : H) :
    Continuous (fun x => ‖E x u‖) := by
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    Real.continuous_sqrt.comp (henergy u)

/-- Compact pointwise energy continuity and source completeness give a
single nonnegative bound on every evaluation operator's norm. -/
-- Review role: MAIN | CompactEvaluationUniformBound.uniform_operator_bound
theorem uniform_operator_bound [CompactSpace X] [CompleteSpace H]
    (E : X → H →L[ℝ] V)
    (henergy : ∀ u, Continuous (fun x => ‖E x u‖ ^ 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖E x‖ ≤ C := by
  have hpoint : ∀ u, ∃ C : ℝ, ∀ x, ‖E x u‖ ≤ C := by
    intro u
    obtain ⟨C, hC⟩ :=
      (isCompact_range (norm_continuous_of_energy E henergy u)).bddAbove
    exact ⟨C, fun x => hC ⟨x, rfl⟩⟩
  obtain ⟨C, hC⟩ := banach_steinhaus (g := E) hpoint
  exact ⟨max C 0, le_max_right _ _, fun x => (hC x).trans (le_max_left _ _)⟩

/-- The resulting bound controls every full-valued section energy by its
source norm, with the same constant for all base points and sections. -/
-- Review role: MAIN | CompactEvaluationUniformBound.uniform_energy_bound
theorem uniform_energy_bound [CompactSpace X] [CompleteSpace H]
    (E : X → H →L[ℝ] V)
    (henergy : ∀ u, Continuous (fun x => ‖E x u‖ ^ 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x u, ‖E x u‖ ^ 2 ≤ C ^ 2 * ‖u‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := uniform_operator_bound E henergy
  refine ⟨C, hC, fun x u => ?_⟩
  have h := (E x).le_opNorm u |>.trans
    (mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg u))
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg (E x u)) h 2

end Drk.FPL.CompactEvaluationUniformBound
