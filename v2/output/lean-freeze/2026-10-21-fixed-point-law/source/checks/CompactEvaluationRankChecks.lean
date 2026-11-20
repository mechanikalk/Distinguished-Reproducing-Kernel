import Drk.Papers.NoFreeParameters.CompactEvaluationRank

/-! Same-measure finite-rank controls. The scaled example keeps evaluation
factor2 and measure factor1/4 together; no finite-rank assumption enters the
generic source theorem. Zero-coisometry and insufficient-envelope controls
check the actual hypotheses rather than a compactness assertion. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
open Drk.FPL.CompactEvaluationRank

private def sampleMeasure : Measure Unit := (1/4 : ℝ≥0∞) • Measure.dirac ()
private instance : IsFiniteMeasure sampleMeasure := by
  constructor
  norm_num [sampleMeasure]

private def evaluation : Unit → ℝ →L[ℝ] ℝ := fun _ =>
  (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ

private theorem sample_integrable (u : ℝ) :
    Integrable (fun x => ‖evaluation x u‖^2) sampleMeasure := by
  change Integrable (fun _ : Unit => ‖2*u‖^2) sampleMeasure
  exact integrable_const _

private theorem sample_parseval (u : ℝ) :
    (∫ x, ‖evaluation x u‖^2 ∂sampleMeasure) = ‖u‖^2 := by
  norm_num [sampleMeasure, evaluation, integral_smul_measure, norm_smul,
    Real.norm_eq_abs, sq_abs]
  rw [mul_pow, sq_abs]
  ring

private theorem sample_bound (n : ℕ) (e : Fin n → ℝ) (he : Orthonormal ℝ e) :
    ∀ᵐ x ∂sampleMeasure, ∑ j, ‖evaluation x (e j)‖^2 ≤ (4 : ℝ) := by
  have hn : n ≤ 1 := by simpa using he.linearIndependent.fintype_card_le_finrank
  filter_upwards with x
  have hs : (∑ j, ‖evaluation x (e j)‖^2) = (n : ℝ)*4 := by
    norm_num [evaluation, he.norm_eq_one]
  rw [hs]
  exact mul_le_of_le_one_left (by norm_num) (by exact_mod_cast hn)

private theorem sample_coisometry :
    evaluation () ∘L (evaluation ()).adjoint =
      (4 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
  apply ContinuousLinearMap.ext
  intro v
  simp [evaluation]
  ring

-- The actual scaled evaluation and actual sampling measure give the sharp rank-one bound.
example {n : ℕ} (e : Fin n → ℝ) (he : Orthonormal ℝ e) : (n : ℝ) ≤ 1 := by
  have h := orthonormal_card_le_integral sampleMeasure evaluation (fun _ => 4)
    (integrable_const _) sample_integrable sample_parseval e he
    (sample_bound n e he)
  simpa [sampleMeasure, integral_smul_measure] using h

-- The value conclusion uses exactly that evaluation and its adjoint, not another surjection.
example : FiniteDimensional ℝ ℝ := by
  exact finite_value_of_same_origin sampleMeasure evaluation (fun _ => 4)
    (integrable_const _) sample_integrable sample_parseval sample_bound
    () 4 (by norm_num) sample_coisometry

-- The adjoint right-inverse has the expected factor1/2 for the factor2 evaluation.
example (v : ℝ) :
    Function.Surjective (evaluation ()) ∧
      (4 : ℝ)⁻¹ • (evaluation ()).adjoint v = v/2 := by
  constructor
  · exact origin_surjective (evaluation ()) 4 (by norm_num) sample_coisometry
  · simp [evaluation]
    ring

-- An envelope whose integral is less than one forces the entire Hilbert carrier to vanish.
example {X H V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (μ : Measure X) (E : X → H →L[ℝ] V) (γ : X → ℝ)
    (hγ : Integrable γ μ) (hint : ∀ u, Integrable (fun x => ‖E x u‖^2) μ)
    (hparseval : ∀ u, (∫ x, ‖E x u‖^2 ∂μ) = ‖u‖^2)
    (hbound : ∀ n (e : Fin n → H), Orthonormal ℝ e →
      ∀ᵐ x ∂μ, ∑ j, ‖E x (e j)‖^2 ≤ γ x)
    (hsmall : (∫ x, γ x ∂μ) < 1) : Subsingleton H := by
  letI := finiteDimensional_of_envelope μ E γ hγ hint hparseval hbound
  have hr := finrank_le_integral μ E γ hγ hint hparseval hbound
  apply (Module.finrank_zero_iff (R := ℝ)).mp
  have : (Module.finrank ℝ H : ℝ) < 1 := lt_of_le_of_lt hr hsmall
  have hnat : Module.finrank ℝ H < 1 := by exact_mod_cast this
  omega

-- d=0 genuinely cannot be used to infer that the origin evaluation is onto.
example : (0 : ℝ →L[ℝ] ℝ) ∘L (0 : ℝ →L[ℝ] ℝ).adjoint =
      (0 : ℝ) • ContinuousLinearMap.id ℝ ℝ ∧
    ¬ Function.Surjective (0 : ℝ →L[ℝ] ℝ) := by
  constructor
  · simp
  · intro h
    obtain ⟨v, hv⟩ := h 1
    simp at hv

-- A zero sampling measure cannot fake Parseval on a nonzero actual section.
example : ¬ (∀ u : ℝ,
    (∫ x : Unit, ‖evaluation x u‖^2 ∂(0 : Measure Unit)) = ‖u‖^2) := by
  intro h
  have he := h 1
  norm_num at he

#print axioms Drk.FPL.CompactEvaluationRank.orthonormal_card_le_integral
#print axioms Drk.FPL.CompactEvaluationRank.finiteDimensional_of_envelope
#print axioms Drk.FPL.CompactEvaluationRank.finrank_le_integral
#print axioms Drk.FPL.CompactEvaluationRank.origin_surjective
#print axioms Drk.FPL.CompactEvaluationRank.finite_value_of_same_origin
