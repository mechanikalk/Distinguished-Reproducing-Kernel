import Drk.Papers.NoFreeParameters.QuaternionicEvaluationRadialObstruction

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Quaternion MeasureTheory Drk.DRK Drk.FPL
open QuaternionicWeightedCubicEvaluation (Carrier evaluation)
open QuaternionicEvaluationRadialObstruction

#print axioms EvaluationRadialObstruction.sampled_span_gram
#print axioms EvaluationRadialObstruction.no_reproduction_of_radial_section
#print axioms EvaluationRadialObstruction.no_convolution_of_radial_section
#print axioms anchor_evaluation
#print axioms radial_evaluation
#print axioms radial_orthogonal
#print axioms radial_ne_zero
#print axioms radial_of_nullspace
#print axioms section_mem_generatedSpan
#print axioms radial_mem_generatedSpan
#print axioms no_operator_reproduction
#print axioms no_transition
#print axioms admitted_empty

-- The finite-section identity uses every real quaternionic coordinate.
example (q : ℍ) : evaluation q radialSection = ((3 * normSq q : ℝ) : ℍ) :=
  radial_evaluation q

-- A positive anisotropic change of value metric preserves nullspaces but
-- is neither an orthogonal frame nor any scalar-coisometry normalization.
private def stretchLinear : ℍ →ₗ[ℝ] ℍ where
  toFun q := ⟨2*q.re, q.imI, q.imJ, q.imK⟩
  map_add' q r := by ext <;> simp; ring
  map_smul' a q := by ext <;> simp; ring

private def stretch : ℍ →L[ℝ] ℍ := stretchLinear.toContinuousLinearMap

private theorem stretch_apply (q : ℍ) : stretch q = ⟨2*q.re, q.imI, q.imJ, q.imK⟩ := rfl

private theorem stretch_zero_iff (q : ℍ) : stretch q = 0 ↔ q = 0 := by
  constructor
  · intro h
    have hr := congrArg (fun z : ℍ => z.re) h
    have hi := congrArg (fun z : ℍ => z.imI) h
    have hj := congrArg (fun z : ℍ => z.imJ) h
    have hk := congrArg (fun z : ℍ => z.imK) h
    simp only [stretch_apply] at hr hi hj hk
    ext <;> simp_all
  · rintro rfl
    exact map_zero _

private theorem stretch_adjoint : stretch.adjoint = stretch := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro q r
  simp [stretch_apply, Quaternion.inner_def]
  ring

private def anisotropic (q : ℍ) : Carrier →L[ℝ] ℍ := stretch ∘L evaluation q

private theorem anisotropic_nullspaces (q : ℍ) (v : Carrier) :
    evaluation q v = 0 ↔ anisotropic q v = 0 :=
  (stretch_zero_iff (evaluation q v)).symm

private theorem anisotropic_diagonal (q v : ℍ) :
    anisotropic q ((anisotropic q).adjoint v) =
      (1 + normSq q)^3 • stretch (stretch v) := by
  simp only [anisotropic, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.comp_apply, stretch_adjoint,
    QuaternionicWeightedCubicEvaluation.evaluation_diagonal, map_smul]

-- At the origin the full value operator has different real and imaginary
-- eigenvalues, so no scalar diagonal hypothesis can be smuggled into scope.
example : ¬ ∃ d : ℝ, (anisotropic 0).comp (anisotropic 0).adjoint =
    d • ContinuousLinearMap.id ℝ ℍ := by
  rintro ⟨d, hd⟩
  have h1 := congrArg (fun T : ℍ →L[ℝ] ℍ => (T 1).re) hd
  have hi := congrArg (fun T : ℍ →L[ℝ] ℍ => (T (⟨0,1,0,0⟩ : ℍ)).imI) hd
  simp only [ContinuousLinearMap.comp_apply, anisotropic_diagonal, stretch_apply] at h1 hi
  norm_num at h1 hi
  linarith

-- Nevertheless the SAME-measure operator convolution is still forbidden.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (label : Ω → ℍ)
    (hi : ∀ a b, Integrable (fun x => EvaluationKernelReproduction.kernel anisotropic a (label x) ∘L
      EvaluationKernelReproduction.kernel anisotropic (label x) b) μ)
    (hr : ∀ a b, (∫ x, EvaluationKernelReproduction.kernel anisotropic a (label x) ∘L
      EvaluationKernelReproduction.kernel anisotropic (label x) b ∂μ) =
        EvaluationKernelReproduction.kernel anisotropic a b) : False :=
  no_operator_reproduction anisotropic anisotropic_nullspaces μ label hi hr

-- The actual transition supplies all integral hypotheses and predecessor
-- production excludes every admitted state, with arbitrary extra content.
example {Ω S V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (F : ℍ → Carrier →L[ℝ] V)
    (hnull : ∀ q v, evaluation q v = 0 ↔ F q v = 0)
    (hK : EvaluationKernelReproduction.kernel F ≠ 0)
    (μ : Measure Ω) (label : Ω → ℍ)
    (inputK : S → ℍ → ℍ → (V →L[ℝ] V)) (extra : S → Prop) (next : S → S)
    (D : (CarriedKernelConvolution.proposal (EvaluationKernelReproduction.kernel F) hK
      μ label (fun U V => U ∘L V) inputK extra next).AdmittedDomain) (s : S) :
    ¬ D.admitted s := admitted_empty F hnull hK μ label inputK extra next D s
