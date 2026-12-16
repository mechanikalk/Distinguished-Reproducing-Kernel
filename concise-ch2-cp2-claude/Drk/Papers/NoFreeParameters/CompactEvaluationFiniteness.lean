import Drk.Papers.NoFreeParameters.CompactEvaluationRank
import Drk.Papers.NoFreeParameters.CompactReproductionMeasure
import Drk.Papers.NoFreeParameters.EvaluationTraceEnvelope
import Drk.Papers.NoFreeParameters.CompactEvaluationUniformBound

/-!
Compact generated-section finiteness from the actual real evaluator.
The SAME E, E*, measure, Parseval identity and positive scalar diagonal
supply the measure bound and trace envelope. The value fiber is explicitly
finite-dimensional; the section Hilbert space is not assumed finite.

Only the squared evaluation norms need be continuous on the compact base.
A global continuous choice of section frame is not required. These are
construction hypotheses, not consequences asserted for every abstract
ClosureProposal. The conclusion is about this compact section Hilbert space,
not the whole state or its noncompact dual RKHS.
-/

noncomputable section
namespace Drk.FPL.CompactEvaluationFiniteness
open MeasureTheory Filter Set

variable {X H V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- A finite VALUE fiber plus the actual integrable scalar diagonal supplies
the family envelope. Finite SECTION dimension is then derived. -/
-- Review role: MAIN | CompactEvaluationFiniteness.finite_of_integrable_diagonal
theorem finite_of_integrable_diagonal [FiniteDimensional ℝ V]
    (μ : Measure X) (E : X → H →L[ℝ] V) (D : X → ℝ)
    (hD : Integrable D μ)
    (hint : ∀ u, Integrable (fun x => ‖E x u‖ ^ 2) μ)
    (hparseval : ∀ u, (∫ x, ‖E x u‖ ^ 2 ∂μ) = ‖u‖ ^ 2)
    (hdiag : ∀ᵐ x ∂μ, ∀ v, E x ((E x).adjoint v) = D x • v) :
    FiniteDimensional ℝ H := by
  let b := stdOrthonormalBasis ℝ V
  apply CompactEvaluationRank.finiteDimensional_of_envelope μ E
    (fun x => EvaluationTraceEnvelope.diagonalTrace b (E x))
    (EvaluationTraceEnvelope.integrable_diagonalTrace μ b E D hD hdiag) hint hparseval
  intro n e he
  exact Eventually.of_forall (fun x =>
    EvaluationTraceEnvelope.finite_family_bound b (E x) e he)

/-- Once rank is derived, the exact trace identity fixes it without an
externally supplied number of coefficient slots. -/
-- Review role: MAIN | CompactEvaluationFiniteness.dimension_eq_of_integrable_diagonal
theorem dimension_eq_of_integrable_diagonal [FiniteDimensional ℝ V]
    (μ : Measure X) (E : X → H →L[ℝ] V) (D : X → ℝ)
    (hD : Integrable D μ)
    (hint : ∀ u, Integrable (fun x => ‖E x u‖ ^ 2) μ)
    (hparseval : ∀ u, (∫ x, ‖E x u‖ ^ 2 ∂μ) = ‖u‖ ^ 2)
    (hdiag : ∀ᵐ x ∂μ, ∀ v, E x ((E x).adjoint v) = D x • v) :
    (Module.finrank ℝ H : ℝ) = (Module.finrank ℝ V : ℝ) * ∫ x, D x ∂μ := by
  letI := finite_of_integrable_diagonal μ E D hD hint hparseval hdiag
  simpa using EvaluationTraceEnvelope.dimension_balance_of_bases μ
    (stdOrthonormalBasis ℝ V) (stdOrthonormalBasis ℝ H) E D hint hparseval hdiag

variable [TopologicalSpace X] [CompactSpace X]

/-- The actual positive value-kernel diagonal supplies detecting sections.
Their continuous energies make the original sampling measure finite. -/
-- Review role: MAIN | CompactEvaluationFiniteness.finite_measure_of_positive_diagonal
theorem finite_measure_of_positive_diagonal [Nontrivial V]
    (μ : Measure X) (E : X → H →L[ℝ] V) (D : X → ℝ)
    (henergy : ∀ u, Continuous (fun x => ‖E x u‖ ^ 2))
    (hint : ∀ u, Integrable (fun x => ‖E x u‖ ^ 2) μ)
    (hpos : ∀ x, 0 < D x)
    (hdiag : ∀ x v, E x ((E x).adjoint v) = D x • v) : IsFiniteMeasure μ := by
  apply CompactReproductionMeasure.finite_of_detecting_energies μ
    (fun u x => ‖E x u‖ ^ 2) henergy (fun _ _ => sq_nonneg _) _ hint
  intro x
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine ⟨(E x).adjoint v, sq_pos_of_pos (norm_pos_iff.mpr ?_)⟩
  rw [hdiag]
  exact smul_ne_zero (hpos x).ne' hv

omit [MeasurableSpace X] [CompactSpace X] in
/-- Finite rank turns energy continuity into continuity of the actual scalar
diagonal. Its regularity need not be assumed independently. -/
-- Review role: BRIDGE | CompactEvaluationFiniteness.scalar_diagonal_continuous
theorem scalar_diagonal_continuous [FiniteDimensional ℝ H]
    [FiniteDimensional ℝ V] [Nontrivial V]
    (E : X → H →L[ℝ] V) (D : X → ℝ)
    (henergy : ∀ u, Continuous (fun x => ‖E x u‖ ^ 2))
    (hdiag : ∀ x v, E x ((E x).adjoint v) = D x • v) : Continuous D := by
  let a := stdOrthonormalBasis ℝ H
  let b := stdOrthonormalBasis ℝ V
  have hd : (Module.finrank ℝ V : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℝ) (M := V)).ne'
  have heq : D = fun x => (Module.finrank ℝ V : ℝ)⁻¹ * ∑ j, ‖E x (a j)‖ ^ 2 := by
    funext x
    have hs : (∑ j, ‖E x (a j)‖ ^ 2) = (Module.finrank ℝ V : ℝ) * D x := by
      rw [← EvaluationTraceEnvelope.diagonalTrace_eq_basis_energy b a]
      simpa using EvaluationTraceEnvelope.diagonalTrace_of_scalar_diagonal
        b (E x) (D x) (hdiag x)
    rw [hs, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  rw [heq]
  exact continuous_const.mul (continuous_finset_sum _ (fun j _ => henergy (a j)))

/-- No finite measure, trace envelope, finite section rank, or continuity of
D is postulated. All follow from the SAME compact evaluation return. -/
-- Review role: MAIN | CompactEvaluationFiniteness.compact_return_finite_and_dimension
theorem compact_return_finite_and_dimension [FiniteDimensional ℝ V] [Nontrivial V]
    (μ : Measure X) (E : X → H →L[ℝ] V) (D : X → ℝ)
    (henergy : ∀ u, Continuous (fun x => ‖E x u‖ ^ 2))
    (hint : ∀ u, Integrable (fun x => ‖E x u‖ ^ 2) μ)
    (hparseval : ∀ u, (∫ x, ‖E x u‖ ^ 2 ∂μ) = ‖u‖ ^ 2)
    (hpos : ∀ x, 0 < D x)
    (hdiag : ∀ x v, E x ((E x).adjoint v) = D x • v) :
    FiniteDimensional ℝ H ∧
      (Module.finrank ℝ H : ℝ) = (Module.finrank ℝ V : ℝ) * ∫ x, D x ∂μ := by
  letI := finite_measure_of_positive_diagonal μ E D henergy hint hpos hdiag
  obtain ⟨C, _, hC⟩ := CompactEvaluationUniformBound.uniform_operator_bound E henergy
  let b := stdOrthonormalBasis ℝ V
  let γ : X → ℝ := fun _ => (Module.finrank ℝ V : ℝ) * C ^ 2
  have hbound : ∀ n (e : Fin n → H), Orthonormal ℝ e →
      ∀ᵐ x ∂μ, ∑ j, ‖E x (e j)‖ ^ 2 ≤ γ x := by
    intro n e he
    apply Eventually.of_forall
    intro x
    exact (EvaluationTraceEnvelope.finite_family_bound b (E x) e he).trans
      (by simpa [γ, b] using
        EvaluationTraceEnvelope.diagonalTrace_le_card_mul_sq b (E x) C (hC x))
  have hfinite := CompactEvaluationRank.finiteDimensional_of_envelope
    μ E γ (integrable_const _) hint hparseval hbound
  letI := hfinite
  have hdiagAE : ∀ᵐ x ∂μ, ∀ v, E x ((E x).adjoint v) = D x • v :=
    Eventually.of_forall hdiag
  refine ⟨hfinite, ?_⟩
  simpa using EvaluationTraceEnvelope.dimension_balance_of_bases μ b
    (stdOrthonormalBasis ℝ H) E D hint hparseval hdiagAE

end Drk.FPL.CompactEvaluationFiniteness
