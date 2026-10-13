import Drk.Papers.NoFreeParameters.QuaternionicEvaluationRadialObstruction
import Drk.Papers.NoFreeParameters.QuaternionicCubicOriginClassification

/-!
Connect existing generation and reconstruction suppliers to the quaternionic
exclusion. A common real Hilbert carrier isometry cancels from the actual
operator kernel. Invertible full-value maps therefore supply the nullspaces
internally, including nonorthogonal value frames and changed carrier
representations. A second endpoint derives evaluation naturality from actual
adjoint-section images, not from an independently postulated nullspace law.

The origin-energy endpoint also connects the existing origin classification
to actual admitted-empty convolution, so its derived constant origin row and
kernel formula are no longer extra inputs. The classifier's geometric inputs
remain explicit; no claim identifies arbitrary full-datum solutions with
these source families. The degree-one quaternionic lift is not substituted
for the distinct norm-cubic carrier.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.QuaternionicGeneratedEvaluationExclusion
open Quaternion MeasureTheory Drk.DRK
open QuaternionicWeightedCubicEvaluation (Carrier evaluation)

variable {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Put an arbitrary represented evaluation on the original carrier using
one common maintained-metric isometry. -/
-- Review role: SUPPORT | QuaternionicGeneratedEvaluationExclusion.pullback
def pullback (F : ℍ → H →L[ℝ] V) (U : Carrier ≃ₗᵢ[ℝ] H) (q : ℍ) :
    Carrier →L[ℝ] V := F q ∘L (U : Carrier →L[ℝ] H)

/-- The same carrier isometry cancels against its adjoint at the internal
composition. The actual kernel, value metric, and measure are unchanged. -/
-- Review role: MAIN | QuaternionicGeneratedEvaluationExclusion.pullback_kernel
theorem pullback_kernel (F : ℍ → H →L[ℝ] V) (U : Carrier ≃ₗᵢ[ℝ] H) :
    EvaluationKernelReproduction.kernel (pullback F U) =
      EvaluationKernelReproduction.kernel F := by
  funext p q
  apply ContinuousLinearMap.ext
  intro v
  simp [EvaluationKernelReproduction.kernel, pullback,
    ContinuousLinearMap.adjoint_comp, LinearIsometryEquiv.adjoint_eq_symm]

/-- Full adjoint-section images derive the whole evaluated action. These
are the section identities supplied by a generated representation transport;
no evaluation-nullspace or quotient action is supplied. -/
-- Review role: MAIN | QuaternionicGeneratedEvaluationExclusion.evaluation_of_section_images
theorem evaluation_of_section_images (F : ℍ → H →L[ℝ] V)
    (U : Carrier ≃ₗᵢ[ℝ] H) (A : ℍ → ℍ ≃ₗᵢ[ℝ] V)
    (hsections : ∀ q v, U ((evaluation q).adjoint v) = (F q).adjoint (A q v))
    (q : ℍ) (f : Carrier) : F q (U f) = A q (evaluation q f) := by
  apply ext_inner_left ℝ
  intro v
  obtain ⟨w, rfl⟩ := (A q).surjective v
  rw [← ContinuousLinearMap.adjoint_inner_left, ← hsections,
    LinearIsometryEquiv.inner_map_map, ContinuousLinearMap.adjoint_inner_left,
    LinearIsometryEquiv.inner_map_map]

omit [CompleteSpace H] [CompleteSpace V] in
/-- Generated evaluation naturality supplies the nullspace comparison on
the maintained carrier. The full value map need only be injective. -/
-- Review role: MAIN | QuaternionicGeneratedEvaluationExclusion.nullspaces_of_evaluation
theorem nullspaces_of_evaluation (F : ℍ → H →L[ℝ] V)
    (U : Carrier ≃ₗᵢ[ℝ] H) (B : ℍ → ℍ →L[ℝ] V)
    (hB : ∀ q, Function.Injective (B q))
    (heval : ∀ q f, F q (U f) = B q (evaluation q f)) (q : ℍ) (f : Carrier) :
    evaluation q f = 0 ↔ pullback F U q f = 0 := by
  change evaluation q f = 0 ↔ F q (U f) = 0
  rw [heval]
  exact ((B q).map_eq_zero_iff (hB q)).symm

/-- Exact operator reproduction in a represented carrier is excluded after
deriving its nullspaces from the actual evaluated transport. -/
-- Review role: MAIN | QuaternionicGeneratedEvaluationExclusion.no_reproduction_of_evaluation
theorem no_reproduction_of_evaluation {Ω : Type*} [MeasurableSpace Ω]
    (F : ℍ → H →L[ℝ] V) (U : Carrier ≃ₗᵢ[ℝ] H)
    (B : ℍ → ℍ →L[ℝ] V) (hB : ∀ q, Function.Injective (B q))
    (heval : ∀ q f, F q (U f) = B q (evaluation q f))
    (μ : Measure Ω) (label : Ω → ℍ)
    (hi : ∀ a b, Integrable (fun x => EvaluationKernelReproduction.kernel F a (label x) ∘L
      EvaluationKernelReproduction.kernel F (label x) b) μ)
    (hr : ∀ a b, (∫ x, EvaluationKernelReproduction.kernel F a (label x) ∘L
      EvaluationKernelReproduction.kernel F (label x) b ∂μ) =
        EvaluationKernelReproduction.kernel F a b) : False := by
  apply QuaternionicEvaluationRadialObstruction.no_operator_reproduction
    (pullback F U) (nullspaces_of_evaluation F U B hB heval) μ label
  · simpa only [pullback_kernel] using hi
  · simpa only [pullback_kernel] using hr

/-- The actual predecessor transition provides all analytic reproduction
inputs; evaluated generation supplies the comparison, not an hnull premise. -/
-- Review role: MAIN | QuaternionicGeneratedEvaluationExclusion.admitted_empty_of_evaluation
theorem admitted_empty_of_evaluation {Ω State : Type*} [MeasurableSpace Ω]
    (F : ℍ → H →L[ℝ] V) (U : Carrier ≃ₗᵢ[ℝ] H)
    (B : ℍ → ℍ →L[ℝ] V) (hB : ∀ q, Function.Injective (B q))
    (heval : ∀ q f, F q (U f) = B q (evaluation q f))
    (hK : EvaluationKernelReproduction.kernel F ≠ 0)
    (μ : Measure Ω) (label : Ω → ℍ)
    (kernelIn : State → ℍ → ℍ → (V →L[ℝ] V)) (extra : State → Prop) (next : State → State)
    (D : (CarriedKernelConvolution.proposal (EvaluationKernelReproduction.kernel F) hK
      μ label (fun A B => A ∘L B) kernelIn extra next).AdmittedDomain)
    (s : State) : ¬ D.admitted s := by
  intro hs
  obtain ⟨p, hp, hout⟩ := D.prior hs
  obtain ⟨hi, hr⟩ := CarriedKernelConvolution.reproduction_of_transition
    (EvaluationKernelReproduction.kernel F) hK μ label (fun A B => A ∘L B)
    kernelIn extra next D (s := p) (t := s) ⟨hp, hout, hs⟩
  exact no_reproduction_of_evaluation F U B hB heval μ label hi
    (fun a b => congrFun (congrFun hr a) b)

/-- A representation given by its actual full section images needs neither
an independently supplied evaluated action nor a nullspace identification. -/
-- Review role: MAIN | QuaternionicGeneratedEvaluationExclusion.admitted_empty_of_section_images
theorem admitted_empty_of_section_images {Ω State : Type*} [MeasurableSpace Ω]
    (F : ℍ → H →L[ℝ] V) (U : Carrier ≃ₗᵢ[ℝ] H) (A : ℍ → ℍ ≃ₗᵢ[ℝ] V)
    (hsections : ∀ q v, U ((evaluation q).adjoint v) = (F q).adjoint (A q v))
    (hK : EvaluationKernelReproduction.kernel F ≠ 0)
    (μ : Measure Ω) (label : Ω → ℍ)
    (kernelIn : State → ℍ → ℍ → (V →L[ℝ] V)) (extra : State → Prop) (next : State → State)
    (D : (CarriedKernelConvolution.proposal (EvaluationKernelReproduction.kernel F) hK
      μ label (fun A B => A ∘L B) kernelIn extra next).AdmittedDomain)
    (s : State) : ¬ D.admitted s :=
  admitted_empty_of_evaluation F U (fun q => (A q : ℍ →L[ℝ] V))
    (fun q => (A q).injective) (evaluation_of_section_images F U A hsections)
    hK μ label kernelIn extra next D s

/-- Every invertible real value frame and common maintained-metric carrier
representation of the already-generated evaluator. -/
-- Review role: SUPPORT | QuaternionicGeneratedEvaluationExclusion.representedEvaluation
def representedEvaluation (U : Carrier ≃ₗᵢ[ℝ] H) (B : ℍ → ℍ ≃L[ℝ] V) (q : ℍ) :
    H →L[ℝ] V := (B q : ℍ →L[ℝ] V) ∘L evaluation q ∘L (U.symm : H →L[ℝ] Carrier)

omit [CompleteSpace H] [CompleteSpace V] in
/-- The evaluator transport is calculated from the represented construction,
including arbitrary nonorthogonal full-value frames. -/
-- Review role: MAIN | QuaternionicGeneratedEvaluationExclusion.represented_evaluation
theorem represented_evaluation (U : Carrier ≃ₗᵢ[ℝ] H) (B : ℍ → ℍ ≃L[ℝ] V)
    (q : ℍ) (f : Carrier) : representedEvaluation U B q (U f) = B q (evaluation q f) := by
  simp [representedEvaluation]

/-- The complete represented operator kernel is calculated from the SAME
adjoints; an invertible value map need not be orthogonal. -/
-- Review role: MAIN | QuaternionicGeneratedEvaluationExclusion.represented_kernel_apply
theorem represented_kernel_apply (U : Carrier ≃ₗᵢ[ℝ] H) (B : ℍ → ℍ ≃L[ℝ] V)
    (p q : ℍ) (v : V) :
    EvaluationKernelReproduction.kernel (representedEvaluation U B) p q v =
      B p (QuaternionicWeightedCubicAudit.kernel p q *
        (B q : ℍ →L[ℝ] V).adjoint v) := by
  simp only [EvaluationKernelReproduction.kernel, representedEvaluation,
    ContinuousLinearMap.adjoint_comp, LinearIsometryEquiv.adjoint_eq_symm,
    ContinuousLinearMap.comp_apply, LinearIsometryEquiv.symm_symm]
  change B p (evaluation p (U.symm (U ((evaluation q).adjoint
    ((B q : ℍ →L[ℝ] V).adjoint v))))) = _
  rw [U.symm_apply_apply, QuaternionicWeightedCubicEvaluation.evaluation_contraction]

/-- Nonzero kernel carriage is supplied by the generated evaluation itself. -/
-- Review role: MAIN | QuaternionicGeneratedEvaluationExclusion.represented_kernel_nonzero
theorem represented_kernel_nonzero (U : Carrier ≃ₗᵢ[ℝ] H) (B : ℍ → ℍ ≃L[ℝ] V) :
    EvaluationKernelReproduction.kernel (representedEvaluation U B) ≠ 0 := by
  intro hK
  let F := representedEvaluation U B
  have hzero (v : V) : F 0 ((F 0).adjoint v) = 0 :=
    congrArg (fun K : ℍ → ℍ → (V →L[ℝ] V) => K 0 0 v) hK
  have hadj (v : V) : (F 0).adjoint v = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [ContinuousLinearMap.adjoint_inner_left, hzero, inner_zero_right]
  have hf (f : H) : F 0 f = 0 := by
    apply ext_inner_left ℝ
    intro v
    rw [← ContinuousLinearMap.adjoint_inner_left, hadj, inner_zero_left, inner_zero_right]
  have hb := hf (U QuaternionicEvaluationRadialObstruction.anchor)
  change representedEvaluation U B 0 (U QuaternionicEvaluationRadialObstruction.anchor) = 0 at hb
  rw [represented_evaluation, QuaternionicEvaluationRadialObstruction.anchor_evaluation] at hb
  exact one_ne_zero ((B 0).injective (hb.trans (map_zero (B 0)).symm))

/-- No separate kernel formula, evaluation naturality, coisometry, or
nullspace law is supplied for these generated representations. -/
-- Review role: MAIN | QuaternionicGeneratedEvaluationExclusion.represented_admitted_empty
theorem represented_admitted_empty {Ω State : Type*} [MeasurableSpace Ω]
    (U : Carrier ≃ₗᵢ[ℝ] H) (B : ℍ → ℍ ≃L[ℝ] V)
    (μ : Measure Ω) (label : Ω → ℍ)
    (kernelIn : State → ℍ → ℍ → (V →L[ℝ] V)) (extra : State → Prop) (next : State → State)
    (D : (CarriedKernelConvolution.proposal
      (EvaluationKernelReproduction.kernel (representedEvaluation U B)) (represented_kernel_nonzero U B)
      μ label (fun A B => A ∘L B) kernelIn extra next).AdmittedDomain)
    (s : State) : ¬ D.admitted s :=
  admitted_empty_of_evaluation (representedEvaluation U B) U
    (fun q => (B q : ℍ →L[ℝ] V)) (fun q => (B q).injective)
    (represented_evaluation U B) (represented_kernel_nonzero U B) μ label kernelIn extra next D s

section OriginClassification
open Filter Topology QuaternionicCubicOriginClassification QuaternionicCompactRecentring

/-- Hook the existing origin-energy classifier directly to actual prior
production. The constant origin row and norm-cubic kernel formula are
conclusions of the existing supplier, not assumptions of this endpoint. -/
-- Review role: MAIN | QuaternionicGeneratedEvaluationExclusion.admitted_empty_of_origin_energy
theorem admitted_empty_of_origin_energy {Ω State : Type*} [MeasurableSpace Ω]
    (K : ℍ → ℍ → ℍ) (hK : K ≠ 0)
    (hcontinuous : ∀ q, Continuous (K q))
    (hiso : OriginIsotropy (K 0)) (h0 : K 0 0 = 1)
    (coeff : Fin 4 → ℍ) (hpoly : ∀ t : ℝ, K 0 (t : ℍ) = axisPolynomial coeff t)
    (hstar : ∀ q, K q 0 = star (K 0 q))
    (hdiag : ∀ q, K q q = (((1 + normSq q)^3 : ℝ) : ℍ))
    (henergy : Tendsto (differenceEnergy K) (𝓝[≠] (0 : ℝ)) (𝓝 3))
    (htransport : ∀ a q r, denominator a q ≠ 0 → denominator a r ≠ 0 →
      rho3 (denominator a q) * K (recentre a q) (recentre a r) *
        star (rho3 (denominator a r)) = radial a ^ 3 • K q r)
    (μ : Measure Ω) (label : Ω → ℍ)
    (kernelIn : State → ℍ → ℍ → ℍ) (extra : State → Prop) (next : State → State)
    (D : (CarriedKernelConvolution.proposal K hK
      μ label (fun a b => a * b) kernelIn extra next).AdmittedDomain)
    (s : State) : ¬ D.admitted s := by
  intro hs
  obtain ⟨p, hp, hout⟩ := D.prior hs
  obtain ⟨hi, hr⟩ := CarriedKernelConvolution.reproduction_of_transition K hK
    μ label (fun a b => a * b) kernelIn extra next D (s := p) (t := s) ⟨hp, hout, hs⟩
  have heq := kernel_eq_of_energy_three K hcontinuous hiso h0 coeff hpoly hstar
    hdiag henergy htransport
  subst K
  exact QuaternionicWeightedCubicAudit.no_positive_reproducing_measure μ label
    (fun a b => hi (QuaternionicCubicMeasureObstruction.probe a)
      (QuaternionicCubicMeasureObstruction.probe b))
    (fun a b => congrFun (congrFun hr (QuaternionicCubicMeasureObstruction.probe a))
      (QuaternionicCubicMeasureObstruction.probe b))

end OriginClassification
end Drk.FPL.QuaternionicGeneratedEvaluationExclusion
