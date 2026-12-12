import Drk.Papers.NoFreeParameters.QuaternionicCubicOriginCasimir
import Drk.Papers.NoFreeParameters.QuaternionicGeneratedEvaluationExclusion

/-!
Two supplier connections for the existing quaternionic cubic branches.
The first combines the SAME Hilbert evaluation's noncompact boost and origin
coisometry with the computed compact cubic generators. It derives the value
degree and nonzero origin evaluation rather than supplying either. The source
coordinates are only a surjective real linear map, so no new source metric is
introduced. This branch does not require an origin-row classification,
recentring, polynomial kernel ansatz, or reproducing measure.

The second removes three redundant inputs of the origin-energy route:
the cubic diagonal gives origin normalization and kernel nonvanishing, and
the existing origin-row classification plus recentering gives the conjugate
origin column. Its remaining geometric identities stay explicit; neither
branch identifies an arbitrary datum with its specified evaluator family.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.QuaternionicCubicSupplierConnection

open Quaternion MeasureTheory Filter Topology Drk.DRK
open QuaternionicCubicOriginCasimir

section Evaluation
variable {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [Nontrivial V]

/-- One cubic diagonal value, the calculated boost multiplier, and origin
coisometry determine the degree on the SAME maintained Hilbert carrier. -/
-- Review role: MAIN | QuaternionicCubicSupplierConnection.degree_one_of_evaluation
theorem degree_one_of_evaluation (l : ℕ)
    (E0 Et : H →L[ℝ] V) (U : H ≃ₗᵢ[ℝ] H)
    (htransport : ∀ f, Et (U f) =
      QuaternionicDiscreteSeriesDiagonal.bundleWeight l (Real.sqrt (1 / 2)) • E0 f)
    (hzero : ∀ v, E0 (E0.adjoint v) = v)
    (hdiag : ∀ v, Et (Et.adjoint v) = (8 : ℝ) • v) : l = 1 := by
  have hr : QuaternionicDiscreteSeriesDiagonal.radial (Real.sqrt (1 / 2)) = 1 / 2 := by
    norm_num [QuaternionicDiscreteSeriesDiagonal.radial, Real.sq_sqrt]
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have he := QuaternionicDiscreteSeriesDiagonal.evaluation_diagonal l
    (Real.sqrt (1 / 2)) (by rw [hr]; norm_num) E0 Et U htransport hzero v
  rw [hdiag, ← QuaternionicDiscreteSeriesDiagonal.bundleWeight_sq l _
    (by rw [hr]; norm_num)] at he
  have hc : QuaternionicDiscreteSeriesDiagonal.bundleWeight l
      (Real.sqrt (1 / 2)) ^ 2 = 8 := (smul_left_injective ℝ hv he).symm
  exact QuaternionicDiscreteSeriesDiagonal.degree_one_of_cubic_diagonal l hc

/-- The finite compact-generator obstruction consumes the actual evaluation
and the boost-derived degree. Origin normalization supplies nonvanishing;
there is no independent nonzero-evaluation or degree-one hypothesis. -/
-- Review role: MAIN | QuaternionicCubicSupplierConnection.no_cubic_evaluation
theorem no_cubic_evaluation (l : ℕ) (active : Fin 2)
    (source : Cubic →ₗ[ℝ] H) (hsource : Function.Surjective source)
    (value : V →ₗ[ℝ] Spin l) (hvalue : Function.Injective value)
    (E0 Et : H →L[ℝ] V) (U : H ≃ₗᵢ[ℝ] H)
    (htransport : ∀ f, Et (U f) =
      QuaternionicDiscreteSeriesDiagonal.bundleWeight l (Real.sqrt (1 / 2)) • E0 f)
    (hzero : ∀ v, E0 (E0.adjoint v) = v)
    (hdiag : ∀ v, Et (Et.adjoint v) = (8 : ℝ) • v)
    (hcompact : ∀ f a c, value (E0 (source (cubicGenerator f a c))) =
      targetGenerator l active f a (value (E0 (source c)))) : False := by
  have hl := degree_one_of_evaluation l E0 Et U htransport hzero hdiag
  subst l
  let T : Cubic →ₗ[ℝ] Spin 1 := value.comp (E0.toLinearMap.comp source)
  have hT : T = 0 := intertwiner_eq_zero active T hcompact
  have hz (x : H) : E0 x = 0 := by
    obtain ⟨c, rfl⟩ := hsource x
    apply hvalue
    have h := congrArg (fun A : Cubic →ₗ[ℝ] Spin 1 => A c) hT
    simpa [T] using h
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact hv ((hzero v).symm.trans (hz (E0.adjoint v)))

/-- The actual inverse-cubic evaluation diagonal supplies both normalization
and the one radial test value. Only the interior real boost axis is needed. -/
-- Review role: MAIN | QuaternionicCubicSupplierConnection.no_cubic_evaluation_of_diagonal
theorem no_cubic_evaluation_of_diagonal (l : ℕ) (active : Fin 2)
    (source : Cubic →ₗ[ℝ] H) (hsource : Function.Surjective source)
    (value : V →ₗ[ℝ] Spin l) (hvalue : Function.Injective value)
    (E : ℝ → H →L[ℝ] V) (U : H ≃ₗᵢ[ℝ] H)
    (htransport : ∀ f, E (Real.sqrt (1 / 2)) (U f) =
      QuaternionicDiscreteSeriesDiagonal.bundleWeight l (Real.sqrt (1 / 2)) • E 0 f)
    (hdiag : ∀ t, 0 < QuaternionicDiscreteSeriesDiagonal.radial t → ∀ v,
      E t ((E t).adjoint v) =
        ((QuaternionicDiscreteSeriesDiagonal.radial t)^3)⁻¹ • v)
    (hcompact : ∀ f a c, value (E 0 (source (cubicGenerator f a c))) =
      targetGenerator l active f a (value (E 0 (source c)))) : False := by
  have h0 (v : V) : E 0 ((E 0).adjoint v) = v := by
    simpa [QuaternionicDiscreteSeriesDiagonal.radial] using
      hdiag 0 (by norm_num [QuaternionicDiscreteSeriesDiagonal.radial]) v
  have hr : QuaternionicDiscreteSeriesDiagonal.radial (Real.sqrt (1 / 2)) = 1 / 2 := by
    norm_num [QuaternionicDiscreteSeriesDiagonal.radial, Real.sq_sqrt]
  have hh (v : V) : E (Real.sqrt (1 / 2)) ((E (Real.sqrt (1 / 2))).adjoint v) =
      (8 : ℝ) • v := by
    have h := hdiag (Real.sqrt (1 / 2)) (by rw [hr]; norm_num) v
    simpa only [hr, show (((1 / 2 : ℝ)^3)⁻¹) = 8 by norm_num] using h
  exact no_cubic_evaluation l active source hsource value hvalue
    (E 0) (E (Real.sqrt (1 / 2))) U htransport h0 hh hcompact

end Evaluation

section Origin
open QuaternionicCubicOriginClassification QuaternionicCompactRecentring

/-- The origin value is already a specialization of the cubic diagonal. -/
-- Review role: BRIDGE | QuaternionicCubicSupplierConnection.origin_of_diagonal
theorem origin_of_diagonal (K : ℍ → ℍ → ℍ)
    (hdiag : ∀ q, K q q = (((1 + normSq q)^3 : ℝ) : ℍ)) : K 0 0 = 1 := by
  simpa using hdiag 0

/-- Nonvanishing is generated by the same diagonal, not a proposal input. -/
-- Review role: BRIDGE | QuaternionicCubicSupplierConnection.nonzero_of_diagonal
theorem nonzero_of_diagonal (K : ℍ → ℍ → ℍ)
    (hdiag : ∀ q, K q q = (((1 + normSq q)^3 : ℝ) : ℍ)) : K ≠ 0 := by
  intro h
  have he := congrArg (fun L : ℍ → ℍ → ℍ => L 0 0) h
  simp [origin_of_diagonal K hdiag] at he

/-- The radial origin row and the actual ordered recentering law determine
the origin column. No global Hermitian-kernel hypothesis is needed. -/
-- Review role: MAIN | QuaternionicCubicSupplierConnection.origin_star_of_recentring
theorem origin_star_of_recentring (K : ℍ → ℍ → ℍ) (c : ℝ)
    (hrow : ∀ q, K 0 q = ((1 + c * normSq q : ℝ) : ℍ))
    (htransport : ∀ a q r, denominator a q ≠ 0 → denominator a r ≠ 0 →
      rho3 (denominator a q) * K (recentre a q) (recentre a r) *
        star (rho3 (denominator a r)) = radial a ^ 3 • K q r)
    (q : ℍ) : K q 0 = star (K 0 q) := by
  have hp : 0 < radial q := by
    have hn := Quaternion.normSq_nonneg (a := q)
    dsimp [radial]
    linarith
  have hd : denominator q q = (radial q : ℍ) := by
    simp [denominator, radial, Quaternion.self_mul_star]
  have hn : denominator q q ≠ 0 := by
    rw [hd]
    intro h
    exact (ne_of_gt hp) (congrArg (fun z : ℍ => z.re) h)
  have h := htransport q q 0 hn (by simp [denominator])
  have hr : rho3 (denominator q q) = ((radial q ^ 3 : ℝ) : ℍ) := by
    rw [hd]
    simp only [rho3, Quaternion.normSq_coe, Quaternion.smul_coe]
    congr 1
  rw [recentre_self, show recentre q 0 = -q by simp [recentre, denominator],
    show denominator q 0 = 1 by simp [denominator], hr] at h
  have hs : (radial q ^ 3) • K 0 (-q) = (radial q ^ 3) • K q 0 := by
    simpa only [rho3, map_one, one_smul, star_one, mul_one,
      Quaternion.coe_mul_eq_smul] using h
  have he : K 0 (-q) = K q 0 :=
    smul_right_injective ℍ (pow_ne_zero 3 (ne_of_gt hp)) hs
  rw [← he, hrow, hrow]
  rw [Quaternion.normSq_neg, Quaternion.star_coe]

/-- The existing origin-energy admission exclusion with its normalization,
nonzero kernel, and conjugate origin column supplied internally. -/
-- Review role: MAIN | QuaternionicCubicSupplierConnection.admitted_empty_of_origin_energy
theorem admitted_empty_of_origin_energy {Ω State : Type*} [MeasurableSpace Ω]
    (K : ℍ → ℍ → ℍ)
    (hcontinuous : ∀ q, Continuous (K q))
    (hiso : OriginIsotropy (K 0))
    (coeff : Fin 4 → ℍ) (hpoly : ∀ t : ℝ, K 0 (t : ℍ) = axisPolynomial coeff t)
    (hdiag : ∀ q, K q q = (((1 + normSq q)^3 : ℝ) : ℍ))
    (henergy : Tendsto (differenceEnergy K) (𝓝[≠] (0 : ℝ)) (𝓝 3))
    (htransport : ∀ a q r, denominator a q ≠ 0 → denominator a r ≠ 0 →
      rho3 (denominator a q) * K (recentre a q) (recentre a r) *
        star (rho3 (denominator a r)) = radial a ^ 3 • K q r)
    (μ : Measure Ω) (label : Ω → ℍ)
    (kernelIn : State → ℍ → ℍ → ℍ) (extra : State → Prop) (next : State → State)
    (D : (CarriedKernelConvolution.proposal K (nonzero_of_diagonal K hdiag)
      μ label (fun a b => a * b) kernelIn extra next).AdmittedDomain)
    (s : State) : ¬ D.admitted s := by
  have h0 := origin_of_diagonal K hdiag
  obtain ⟨c, hc⟩ := origin_row (K 0) hiso h0 coeff hpoly
  exact QuaternionicGeneratedEvaluationExclusion.admitted_empty_of_origin_energy K
    (nonzero_of_diagonal K hdiag) hcontinuous hiso h0 coeff hpoly
    (origin_star_of_recentring K c hc htransport) hdiag henergy htransport
    μ label kernelIn extra next D s

end Origin
end Drk.FPL.QuaternionicCubicSupplierConnection
