import Drk.Papers.NoFreeParameters.QuaternionicCubicSupplierConnection

noncomputable section
open Quaternion MeasureTheory Filter Topology Drk.DRK Drk.FPL
open QuaternionicCubicSupplierConnection QuaternionicCubicOriginCasimir
open QuaternionicCubicOriginClassification QuaternionicCompactRecentring

#print axioms degree_one_of_evaluation
#print axioms no_cubic_evaluation
#print axioms no_cubic_evaluation_of_diagonal
#print axioms origin_of_diagonal
#print axioms nonzero_of_diagonal
#print axioms origin_star_of_recentring
#print axioms QuaternionicCubicSupplierConnection.admitted_empty_of_origin_energy

private def halfEvaluation : ℍ →L[ℝ] ℍ :=
  QuaternionicDiscreteSeriesDiagonal.bundleWeight 1 (Real.sqrt (1 / 2)) •
    ContinuousLinearMap.id ℝ ℍ

-- The noncompact evaluation conditions alone are consistent: the actual
-- degree-one multiplier supplies them on the unaltered quaternion norm.
private theorem half_diagonal (v : ℍ) :
    halfEvaluation (halfEvaluation.adjoint v) = (8 : ℝ) • v := by
  have ha : halfEvaluation.adjoint = halfEvaluation := by simp [halfEvaluation]
  rw [ha]
  change QuaternionicDiscreteSeriesDiagonal.bundleWeight 1 (Real.sqrt (1 / 2)) •
    (QuaternionicDiscreteSeriesDiagonal.bundleWeight 1 (Real.sqrt (1 / 2)) • v) = _
  rw [smul_smul, ← pow_two, QuaternionicDiscreteSeriesDiagonal.bundleWeight_sq_half]
  norm_num

example : (1 : ℕ) = 1 := degree_one_of_evaluation 1
  (ContinuousLinearMap.id ℝ ℍ) halfEvaluation (LinearIsometryEquiv.refl ℝ ℍ)
  (fun _ => rfl) (fun _ => by simp) half_diagonal

-- Arbitrary real source coordinates are allowed; they are not assumed
-- isometric, quaternion-linear, or equal to an imposed evaluation metric.
example {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [Nontrivial V]
    (l : ℕ) (active : Fin 2) (S : Cubic ≃ₗ[ℝ] H)
    (B : V →ₗ[ℝ] Spin l) (hB : Function.Injective B)
    (E0 Et : H →L[ℝ] V) (U : H ≃ₗᵢ[ℝ] H)
    (hboost : ∀ f, Et (U f) =
      QuaternionicDiscreteSeriesDiagonal.bundleWeight l (Real.sqrt (1 / 2)) • E0 f)
    (hzero : ∀ v, E0 (E0.adjoint v) = v)
    (hdiag : ∀ v, Et (Et.adjoint v) = (8 : ℝ) • v)
    (hcompact : ∀ f a c, B (E0 (S (cubicGenerator f a c))) =
      targetGenerator l active f a (B (E0 (S c)))) : False :=
  no_cubic_evaluation l active S.toLinearMap S.surjective B hB
    E0 Et U hboost hzero hdiag hcompact

-- The column is actually derived from the existing ordered transport law;
-- its supplier is tested on the literal norm-cubic constructor.
example (q : ℍ) : QuaternionicWeightedCubicAudit.kernel q 0 =
    star (QuaternionicWeightedCubicAudit.kernel 0 q) :=
  origin_star_of_recentring QuaternionicWeightedCubicAudit.kernel 0
    (fun q => by simp [QuaternionicWeightedCubicAudit.kernel_zero_left])
    kernel_recentring q

example : QuaternionicWeightedCubicAudit.kernel ≠ 0 :=
  nonzero_of_diagonal _ QuaternionicWeightedCubicAudit.diagonal

-- The public action endpoint has no supplied hK, h0, or hstar. Its remaining
-- origin-energy and value-transport hypotheses are visible in this signature.
example {Ω State : Type*} [MeasurableSpace Ω]
    (K : ℍ → ℍ → ℍ) (hc : ∀ q, Continuous (K q))
    (hi : OriginIsotropy (K 0)) (coeff : Fin 4 → ℍ)
    (hp : ∀ t : ℝ, K 0 (t : ℍ) = axisPolynomial coeff t)
    (hd : ∀ q, K q q = (((1 + normSq q)^3 : ℝ) : ℍ))
    (he : Tendsto (differenceEnergy K) (𝓝[≠] (0 : ℝ)) (𝓝 3))
    (ht : ∀ a q r, denominator a q ≠ 0 → denominator a r ≠ 0 →
      rho3 (denominator a q) * K (recentre a q) (recentre a r) *
        star (rho3 (denominator a r)) = radial a ^ 3 • K q r)
    (μ : Measure Ω) (label : Ω → ℍ)
    (inputK : State → ℍ → ℍ → ℍ) (extra : State → Prop) (next : State → State)
    (D : (CarriedKernelConvolution.proposal K (nonzero_of_diagonal K hd)
      μ label (fun a b => a * b) inputK extra next).AdmittedDomain) (s : State) :
    ¬ D.admitted s :=
  QuaternionicCubicSupplierConnection.admitted_empty_of_origin_energy
    K hc hi coeff hp hd he ht μ label inputK extra next D s
