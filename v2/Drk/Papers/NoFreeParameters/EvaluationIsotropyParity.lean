import Drk.Papers.NoFreeParameters.EvaluationHorizontalJet
import Drk.Papers.NoFreeParameters.QuaternionicCompactIsotropy

/-!
A tangent-reversing isotropy element acts by a scalar sign on the entire
value fiber. Differentiating the SAME evaluation covariance then gives
opposite parities for the evaluation and its first derivative. Their actual
adjoint contraction vanishes. Thus the horizontal jet equals the ordinary
jet in this specified equivariant frame; no independent connection term is
set to zero and no complex field is selected.

The actual quaternionic two-factor evaluator supplies such a sign action.
This is a connection-identification bridge. Global compact bundle coverage,
its section measure, and the spectral decomposition remain separate.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.EvaluationIsotropyParity

open Filter Topology
open scoped RealInnerProductSpace

variable {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Opposite parities under the same orthogonal carrier action annihilate
its full value-side vertical derivative. -/
-- Review role: MAIN | EvaluationIsotropyParity.vertical_zero_of_parity
theorem vertical_zero_of_parity (E J : H →L[ℝ] V) (U : H →L[ℝ] H)
    (hU : U.comp U.adjoint = 1) (σ : ℝ) (hσ : σ * σ = 1)
    (hE : E.comp U = σ • E) (hJ : J.comp U = (-σ) • J) :
    J.comp E.adjoint = 0 := by
  have hid : (J.comp U).comp (E.comp U).adjoint = J.comp E.adjoint := by
    rw [ContinuousLinearMap.adjoint_comp]
    calc
      _ = J.comp ((U.comp U.adjoint).comp E.adjoint) := by
        simp only [ContinuousLinearMap.comp_assoc]
      _ = _ := by rw [hU]; simp [ContinuousLinearMap.one_def]
  rw [hE, hJ] at hid
  have hneg : -(J.comp E.adjoint) = J.comp E.adjoint := by
    simpa [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      smul_smul, neg_mul, hσ] using hid
  apply ContinuousLinearMap.ext
  intro v
  have hv := congrArg (fun A : V →L[ℝ] V => A v) hneg
  have hv' : -(J (E.adjoint v)) = J (E.adjoint v) := hv
  have htwo : (2 : ℝ) • J (E.adjoint v) = 0 := by
    rw [two_smul]
    exact neg_eq_iff_add_eq_zero.mp hv'
  exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)

omit [CompleteSpace H] [CompleteSpace V] in
/-- Evaluation covariance along a reflected coordinate curve supplies the
opposite derivative parity by uniqueness of an ordinary derivative. -/
-- Review role: MAIN | EvaluationIsotropyParity.derivative_parity
 theorem derivative_parity (F : ℝ → H →L[ℝ] V) (J : H →L[ℝ] V)
    (U : H →L[ℝ] H) (σ : ℝ)
    (hd : HasDerivAt F J 0)
    (hcov : ∀ᶠ t in 𝓝 (0 : ℝ), (F (-t)).comp U = σ • F t) :
    J.comp U = (-σ) • J := by
  have hn : HasDerivAt (fun t : ℝ => F (-t)) (-J) 0 := by
    simpa using hd.scomp_of_eq 0 (hasDerivAt_neg (0 : ℝ)) (by simp)
  have hleft : HasDerivAt (fun t : ℝ => (F (-t)).comp U) ((-J).comp U) 0 := by
    simpa using hn.clm_comp (hasDerivAt_const (0 : ℝ) U)
  have hright : HasDerivAt (fun t : ℝ => σ • F t) (σ • J) 0 := hd.const_smul σ
  have he := (hleft.congr_of_eventuallyEq (Filter.EventuallyEq.symm hcov)).unique hright
  have hneg := congrArg (fun A : H →L[ℝ] V => -A) he
  simpa using hneg

/-- No derivative is taken through an unspecified presentation limit: the
curve and its actual evaluation derivative occur explicitly here. -/
-- Review role: MAIN | EvaluationIsotropyParity.vertical_zero_of_evaluation_curve
 theorem vertical_zero_of_evaluation_curve
    (F : ℝ → H →L[ℝ] V) (J : H →L[ℝ] V) (U : H →L[ℝ] H)
    (hU : U.comp U.adjoint = 1) (σ : ℝ) (hσ : σ * σ = 1)
    (hd : HasDerivAt F J 0)
    (hcov : ∀ᶠ t in 𝓝 (0 : ℝ), (F (-t)).comp U = σ • F t) :
    J.comp (F 0).adjoint = 0 := by
  have he : (F 0).comp U = σ • F 0 := by simpa using hcov.self_of_nhds
  exact vertical_zero_of_parity (F 0) J U hU σ hσ he
    (derivative_parity F J U σ hd hcov)

/-- The ordinary derivative is already horizontal in this equivariant frame. -/
-- Review role: BRIDGE | EvaluationIsotropyParity.horizontal_eq_of_vertical_zero
 theorem horizontal_eq_of_vertical_zero (E J : H →L[ℝ] V)
    (hv : J.comp E.adjoint = 0) : EvaluationHorizontalJet.horizontalJet E J = J := by
  simp [EvaluationHorizontalJet.horizontalJet, EvaluationHorizontalJet.complement,
    ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.comp_assoc, hv,
    ContinuousLinearMap.one_def]

/-- Consequently the calculated metric is J J*, without subtracting an
unidentified vertical response. Normalization is not needed for this equality. -/
-- Review role: BRIDGE | EvaluationIsotropyParity.metric_eq_of_vertical_zero
 theorem metric_eq_of_vertical_zero (E J : H →L[ℝ] V)
    (hv : J.comp E.adjoint = 0) :
    EvaluationHorizontalJet.metric E J = J.comp J.adjoint := by
  rw [EvaluationHorizontalJet.metric, horizontal_eq_of_vertical_zero E J hv]

/-- For the actual quaternionic evaluator the element (-1,1) reflects the
label and acts by minus identity on the FULL real quaternionic value. -/
-- Review role: MAIN | EvaluationIsotropyParity.quaternionic_evaluation_parity
 theorem quaternionic_evaluation_parity (q : Quaternion ℝ)
    (v : QuaternionicEvaluationPair.Carrier) :
    QuaternionicEvaluationPair.evaluation (-q)
      (QuaternionicCompactIsotropy.isotropy (-1) 1 v) =
        -QuaternionicEvaluationPair.evaluation q v := by
  simpa using QuaternionicCompactIsotropy.evaluation_transport (-1) 1 q
    (by simp) v

end Drk.FPL.EvaluationIsotropyParity
