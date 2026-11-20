import Drk.Papers.NoFreeParameters.ReproductiveAdjointCovariance
import Drk.Papers.NoFreeParameters.KernelEvaluationCommutant

/-!
For real Hilbert evaluations whose value-side Gram is a nonzero scalar
identity, the evaluation nullspace determines the normalized local energy.
Consequently a real Hilbert isometry carrying evaluation nullspaces transports
the local Gram family with the calculated ratio of its diagonal weights.
No complex scalar action or value-fiber multiplier is prescribed.

The scalar-coisometry property is calculated below for the existing complex
scalar RKHS evaluation regarded as a real map. This does not select scalar
RKHS fibers for an arbitrary candidate, or derive fiber preservation from
ambient norm preservation alone.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.EvaluationNullspaceTransport
open ReproductiveAdjointCovariance
open scoped InnerProductSpace

variable {H H' V W : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- The local orthogonal projection onto the evaluation's active space. Its
projection properties are consequences of the stated value-side Gram law. -/
-- Review role: SUPPORT | EvaluationNullspaceTransport.normalizedEnergy
def normalizedEnergy (E : H →L[ℝ] V) (d : ℝ) : H →L[ℝ] H := d⁻¹ • gram E

private theorem residual_null (E : H →L[ℝ] V) (d : ℝ) (hd : d ≠ 0)
    (hE : E.comp E.adjoint = d • ContinuousLinearMap.id ℝ V) (v : H) :
    E (v - normalizedEnergy E d v) = 0 := by
  have hh := congrArg (fun L : V →L[ℝ] V => L (E v)) hE
  change E (E.adjoint (E v)) = d • E v at hh
  simp only [map_sub, normalizedEnergy, ContinuousLinearMap.smul_apply, gram,
    ContinuousLinearMap.comp_apply, map_smul, hh, smul_smul, inv_mul_cancel₀ hd,
    one_smul, sub_self]

private theorem normalized_orthogonal (E : H →L[ℝ] V) (d : ℝ) (v w : H)
    (hw : E w = 0) : inner ℝ (normalizedEnergy E d v) w = 0 := by
  simp [normalizedEnergy, gram, real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left, hw]

/-- Same evaluation nullspace determines the normalized Gram, even with
unrelated real value spaces and no given map between their scalar fibers. -/
-- Review role: MAIN | EvaluationNullspaceTransport.normalizedEnergy_eq_of_nullspace
theorem normalizedEnergy_eq_of_nullspace (E : H →L[ℝ] V) (F : H →L[ℝ] W)
    (d e : ℝ) (hd : d ≠ 0) (he : e ≠ 0)
    (hE : E.comp E.adjoint = d • ContinuousLinearMap.id ℝ V)
    (hF : F.comp F.adjoint = e • ContinuousLinearMap.id ℝ W)
    (hnull : ∀ v, E v = 0 ↔ F v = 0) :
    normalizedEnergy E d = normalizedEnergy F e := by
  apply ContinuousLinearMap.ext
  intro v
  let p := normalizedEnergy E d v
  let q := normalizedEnergy F e v
  have hrE : E (v - p) = 0 := residual_null E d hd hE v
  have hrF : F (v - q) = 0 := residual_null F e he hF v
  have hrE' : E (v - q) = 0 := (hnull _).mpr hrF
  have hdiff : E (p - q) = 0 := by
    calc
      E (p - q) = E ((v - q) - (v - p)) :=
        congrArg E (by abel)
      _ = 0 := by rw [map_sub, hrE', hrE, sub_self]
  have hdiff' : F (p - q) = 0 := (hnull _).mp hdiff
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_left, normalized_orthogonal E d v (p - q) hdiff,
    normalized_orthogonal F e v (p - q) hdiff', sub_self]

/-- A real isometry and its transported evaluation radicals recover the
energy covariance with the exact diagonal ratio. Global norm preservation
alone is insufficient: radical transport is still explicit. -/
-- Review role: MAIN | EvaluationNullspaceTransport.energy_transport_of_nullspace
theorem energy_transport_of_nullspace (E : H →L[ℝ] V) (F : H' →L[ℝ] W)
    (U : H ≃ₗᵢ[ℝ] H') (d e : ℝ) (hd : d ≠ 0) (he : e ≠ 0)
    (hE : E.comp E.adjoint = d • ContinuousLinearMap.id ℝ V)
    (hF : F.comp F.adjoint = e • ContinuousLinearMap.id ℝ W)
    (hnull : ∀ v, E v = 0 ↔ F (U v) = 0) (v : H) :
    U (gram E v) = (d / e) • gram F (U v) := by
  let FU : H →L[ℝ] W := F.comp (U : H →L[ℝ] H')
  have hFU : FU.comp FU.adjoint = e • ContinuousLinearMap.id ℝ W := by
    simp only [FU, ContinuousLinearMap.adjoint_comp, U.adjoint_eq_symm]
    apply ContinuousLinearMap.ext
    intro w
    change F (U (U.symm (F.adjoint w))) = e • w
    rw [U.apply_symm_apply]
    exact congrArg (fun A : W →L[ℝ] W => A w) hF
  have hh := normalizedEnergy_eq_of_nullspace E FU d e hd he hE hFU hnull
  have hv := congrArg (fun L : H →L[ℝ] H => U (L v)) hh
  change U (d⁻¹ • gram E v) = U (e⁻¹ • gram FU v) at hv
  have hgram : gram FU v = U.symm (gram F (U v)) := by
    simp [gram, FU, ContinuousLinearMap.adjoint_comp, U.adjoint_eq_symm]
  rw [hgram, map_smul, map_smul, U.apply_symm_apply] at hv
  have hm := congrArg (fun z : H' => d • z) hv
  simpa only [smul_smul, mul_inv_cancel₀ hd, one_smul, div_eq_mul_inv] using hm

section ScalarRKHS

variable {K X : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [RKHS ℂ K X ℂ]

local instance : InnerProductSpace ℝ K := InnerProductSpace.rclikeToReal ℂ K

/-- Existing scalar RKHS evaluation, retaining its full real two-plane target. -/
-- Review role: SUPPORT | EvaluationNullspaceTransport.realEvaluation
def realEvaluation (x : X) : K →L[ℝ] ℂ :=
  (KernelEvaluationCommutant.evaluation x).restrictScalars ℝ

/-- Taking the real adjoint retains the actual full kernel insertion. -/
-- Review role: BRIDGE | EvaluationNullspaceTransport.realEvaluation_adjoint
theorem realEvaluation_adjoint (x : X) :
    (realEvaluation (K := K) x).adjoint = (RKHS.kerFun K x).restrictScalars ℝ := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro a v
  change (inner ℂ (RKHS.kerFun K x a) v).re = (inner ℂ a (v x)).re
  rw [RKHS.kerFun_inner]

/-- The value-side Gram is calculated from the original RKHS diagonal. -/
-- Review role: MAIN | EvaluationNullspaceTransport.realEvaluation_coisometry
theorem realEvaluation_coisometry (x : X) :
    (realEvaluation (K := K) x).comp (realEvaluation x).adjoint =
      ‖RKHS.kerFun K x 1‖ ^ 2 • ContinuousLinearMap.id ℝ ℂ := by
  have hdiag : RKHS.kernel K x x 1 = (‖RKHS.kerFun K x 1‖ ^ 2 : ℝ) := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (RKHS.kerFun K x 1)
    rw [RKHS.kerFun_inner, RKHS.kerFun_apply] at h
    simpa only [RCLike.inner_apply, map_one, mul_one, Complex.ofReal_pow] using h
  rw [realEvaluation_adjoint]
  apply ContinuousLinearMap.ext
  intro a
  change (RKHS.kerFun K x a) x = (‖RKHS.kerFun K x 1‖ ^ 2) • a
  rw [RKHS.kerFun_apply]
  have h := (RKHS.kernel K x x).map_smul a (1 : ℂ)
  simp only [smul_eq_mul, mul_one] at h
  rw [h, hdiag, Complex.real_smul, mul_comm]

/-- The real adjoint Gram is exactly the same local energy used by the
whole-RKHS commutant calculation, not an independently normalized family. -/
-- Review role: BRIDGE | EvaluationNullspaceTransport.realEvaluation_gram
theorem realEvaluation_gram (x : X) :
    gram (realEvaluation (K := K) x) =
      (KernelEvaluationCommutant.energy x).restrictScalars ℝ := by
  rw [gram, realEvaluation_adjoint]
  rfl

/-- On the actual scalar RKHS, a real isometry carrying evaluation fibers
already supplies local energy covariance. No scalar law for U is assumed. -/
-- Review role: MAIN | EvaluationNullspaceTransport.rkhs_energy_of_fibers
theorem rkhs_energy_of_fibers (U : K ≃ₗᵢ[ℝ] K) (x y : X)
    (hx : RKHS.kerFun K x 1 ≠ 0) (hy : RKHS.kerFun K y 1 ≠ 0)
    (hnull : ∀ v : K, v x = 0 ↔ (U v) y = 0) (v : K) :
    U (KernelEvaluationCommutant.energy x v) =
      (‖RKHS.kerFun K x 1‖ ^ 2 / ‖RKHS.kerFun K y 1‖ ^ 2) •
        KernelEvaluationCommutant.energy y (U v) := by
  have h := energy_transport_of_nullspace
    (realEvaluation (K := K) x) (realEvaluation (K := K) y) U
    (‖RKHS.kerFun K x 1‖ ^ 2) (‖RKHS.kerFun K y 1‖ ^ 2)
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hy))
    (realEvaluation_coisometry x) (realEvaluation_coisometry y) hnull v
  rw [realEvaluation_gram, realEvaluation_gram] at h
  exact h

end ScalarRKHS

end Drk.FPL.EvaluationNullspaceTransport
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
