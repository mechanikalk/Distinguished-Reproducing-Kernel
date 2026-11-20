import Drk.Papers.NoFreeParameters.QuaternionicGeneratedEvaluationExclusion
import Drk.Papers.NoFreeParameters.QuaternionicEvaluationFrameReturn

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Quaternion MeasureTheory Filter Topology Drk.DRK Drk.FPL
open QuaternionicWeightedCubicEvaluation (Carrier evaluation)
open QuaternionicGeneratedEvaluationExclusion

#print axioms pullback_kernel
#print axioms evaluation_of_section_images
#print axioms nullspaces_of_evaluation
#print axioms no_reproduction_of_evaluation
#print axioms admitted_empty_of_evaluation
#print axioms admitted_empty_of_section_images
#print axioms represented_evaluation
#print axioms represented_kernel_apply
#print axioms represented_kernel_nonzero
#print axioms represented_admitted_empty
#print axioms admitted_empty_of_origin_energy

-- Common carrier transport can change every coefficient while the actual
-- operator kernel cancels it against its adjoint.
example : EvaluationKernelReproduction.kernel
    (pullback evaluation (LinearIsometryEquiv.neg ℝ : Carrier ≃ₗᵢ[ℝ] Carrier)) =
      QuaternionicEvaluationConvolution.operatorKernel :=
  pullback_kernel evaluation _

private def doubleValue : ℍ ≃L[ℝ] ℍ where
  toFun q := (2 : ℝ) • q
  invFun q := (1 / 2 : ℝ) • q
  left_inv q := by simp [smul_smul]
  right_inv q := by simp [smul_smul]
  map_add' q r := smul_add _ _ _
  map_smul' a q := by simp [smul_smul, mul_comm]
  continuous_toFun := continuous_const.smul continuous_id
  continuous_invFun := continuous_const.smul continuous_id

private theorem doubleValue_adjoint : (doubleValue : ℍ →L[ℝ] ℍ).adjoint =
    (2 : ℝ) • ContinuousLinearMap.id ℝ ℍ := by
  change ((2 : ℝ) • ContinuousLinearMap.id ℝ ℍ).adjoint = _
  simp

-- A nonorthogonal value frame changes the actual kernel normalization; the
-- endpoint still excludes it without invoking the old cubic coisometry.
example : EvaluationKernelReproduction.kernel
    (representedEvaluation (LinearIsometryEquiv.neg ℝ : Carrier ≃ₗᵢ[ℝ] Carrier)
      (fun _ => doubleValue)) 0 0 1 = (4 : ℍ) := by
  rw [represented_kernel_apply, doubleValue_adjoint]
  ext <;> norm_num [doubleValue, QuaternionicWeightedCubicAudit.kernel_zero_left,
    QuaternionAlgebra.re_ofNat, QuaternionAlgebra.imI_ofNat,
    QuaternionAlgebra.imJ_ofNat, QuaternionAlgebra.imK_ofNat]

-- Existing orthogonal frame presentations supply their nullspaces by the
-- proved frame theorem; no hnull is a new input at this call site.
example {Ω S : Type*} [MeasurableSpace Ω] (A : ℍ → ℍ ≃ₗᵢ[ℝ] ℍ)
    (μ : Measure Ω) (label : Ω → ℍ)
    (inputK : S → ℍ → ℍ → (ℍ →L[ℝ] ℍ)) (extra : S → Prop) (next : S → S)
    (D : (CarriedKernelConvolution.proposal (QuaternionicEvaluationFrameReturn.operatorKernel A)
      (QuaternionicEvaluationFrameReturn.operatorKernel_nonzero A)
      μ label (fun U V => U ∘L V) inputK extra next).AdmittedDomain) (s : S) :
    ¬ D.admitted s :=
  QuaternionicEvaluationRadialObstruction.admitted_empty
    (QuaternionicEvaluationFrameReturn.evaluation A)
    (fun q v => (QuaternionicEvaluationFrameReturn.evaluation_zero_iff A q v).symm)
    (QuaternionicEvaluationFrameReturn.operatorKernel_nonzero A)
    μ label inputK extra next D s

-- Section images supply evaluation naturality internally, including any
-- common representation of the maintained real carrier.
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (U : Carrier ≃ₗᵢ[ℝ] H) (A : ℍ → ℍ ≃ₗᵢ[ℝ] ℍ) (q : ℍ) (f : Carrier) :
    representedEvaluation U (fun q => (A q).toContinuousLinearEquiv) q (U f) =
      A q (evaluation q f) := by
  apply evaluation_of_section_images _ U A
  intro p v
  simp only [representedEvaluation, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.comp_apply]
  change U ((evaluation p).adjoint v) =
    (U.symm : H →L[ℝ] Carrier).adjoint
      ((evaluation p).adjoint ((A p : ℍ →L[ℝ] ℍ).adjoint (A p v)))
  rw [LinearIsometryEquiv.adjoint_eq_symm, LinearIsometryEquiv.adjoint_eq_symm]
  change U ((evaluation p).adjoint v) = U ((evaluation p).adjoint ((A p).symm (A p v)))
  rw [LinearIsometryEquiv.symm_apply_apply]

-- The final actual-action endpoint needs no hnull, hdiag, hkernel, heval,
-- nor a separately supplied nonzero-kernel proof for generated presentations.
example {Ω S H V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (U : Carrier ≃ₗᵢ[ℝ] H) (B : ℍ → ℍ ≃L[ℝ] V)
    (μ : Measure Ω) (label : Ω → ℍ)
    (inputK : S → ℍ → ℍ → (V →L[ℝ] V)) (extra : S → Prop) (next : S → S)
    (D : (CarriedKernelConvolution.proposal
      (EvaluationKernelReproduction.kernel (representedEvaluation U B))
      (represented_kernel_nonzero U B)
      μ label (fun A B => A ∘L B) inputK extra next).AdmittedDomain) (s : S) :
    ¬ D.admitted s := represented_admitted_empty U B μ label inputK extra next D s

-- The source classifier is now connected directly to same-kernel admission,
-- retaining its actual geometric inputs but not repeating its conclusions.
example {Ω S : Type*} [MeasurableSpace Ω]
    (K : ℍ → ℍ → ℍ) (hK : K ≠ 0)
    (hcontinuous : ∀ q, Continuous (K q))
    (hiso : QuaternionicCubicOriginClassification.OriginIsotropy (K 0)) (h0 : K 0 0 = 1)
    (coeff : Fin 4 → ℍ)
    (hpoly : ∀ t : ℝ, K 0 (t : ℍ) = QuaternionicCubicOriginClassification.axisPolynomial coeff t)
    (hstar : ∀ q, K q 0 = star (K 0 q))
    (hdiag : ∀ q, K q q = (((1 + normSq q)^3 : ℝ) : ℍ))
    (henergy : Tendsto (QuaternionicCubicOriginClassification.differenceEnergy K)
      (𝓝[≠] (0 : ℝ)) (𝓝 3))
    (htransport : ∀ a q r, QuaternionicCompactRecentring.denominator a q ≠ 0 →
      QuaternionicCompactRecentring.denominator a r ≠ 0 →
      QuaternionicCompactRecentring.rho3 (QuaternionicCompactRecentring.denominator a q) *
        K (QuaternionicCompactRecentring.recentre a q) (QuaternionicCompactRecentring.recentre a r) *
        star (QuaternionicCompactRecentring.rho3 (QuaternionicCompactRecentring.denominator a r)) =
        QuaternionicCompactRecentring.radial a ^ 3 • K q r)
    (μ : Measure Ω) (label : Ω → ℍ)
    (inputK : S → ℍ → ℍ → ℍ) (extra : S → Prop) (next : S → S)
    (D : (CarriedKernelConvolution.proposal K hK μ label (fun a b => a * b)
      inputK extra next).AdmittedDomain) (s : S) : ¬ D.admitted s :=
  admitted_empty_of_origin_energy K hK hcontinuous hiso h0 coeff hpoly hstar hdiag
    henergy htransport μ label inputK extra next D s
