-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Drk.Papers.NoFreeParameters.OctonionicEvaluationReproduction
import Drk.Papers.NoFreeParameters.OctonionicLeftBoundaryDefect

/-!
A real evaluation calculation isolating what the reference octonionic diagonal
and isotropy do not determine. The value fiber is the whole Euclidean R8.
Nine real scalar features evaluate nine such coefficient vectors; their actual
adjoints give a positive operator kernel with whole origin row equal to the
identity and diagonal `(1 - normSq p)^(-3)` on the strict ball.

Every reference Fano symmetry preserves this kernel. Nevertheless the same
seventeen-point coefficient packet used for the literal octonionic endpoint
has energy zero here, rather than its negative energy. Thus those diagonal,
origin, adjointness and reference-symmetry calculations alone cannot supply
the missing off-diagonal unit-column identity for that literal endpoint.

This is a diagnostic feature model, not a full DRK realization or an
admissible alternative established by the complete datum. Its same actual
operator kernel also reproduces under one displayed positive atomic measure:
mass 9/13 at the origin and 1/52 at each signed axis of radius squared 2/3.
Both integrability and the full operator Bochner identity are calculated.

This measure is not identified with the maintained geometric measure. The
shared inverse-cubic diagonal and real value metric do not identify the full
mixed-jet, Chern or contact geometry. No complete boundary or simultaneous
recursive realization is supplied; the features and atomic measure are
explicit controls, not claimed consequences of the datum.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.OctonionicRadialEvaluationAudit
open OctonionicBoundaryObstruction OctonionicCubicEndpoint
open OctonionicCubicEndpointFiniteObstruction OctonionicEvaluationReproduction
open scoped BigOperators RealInnerProductSpace

-- Review role: SUPPORT | OctonionicRadialEvaluationAudit.Carrier
abbrev Carrier := PiLp 2 (fun _ : Fin 9 => Value)

-- Review role: SUPPORT | OctonionicRadialEvaluationAudit.weight
def weight (p : Horizontal) : ℝ :=
  Real.sqrt ((3 - 3 * normSq p + normSq p ^ 2) / (1 - normSq p) ^ 3)

-- Review role: SUPPORT | OctonionicRadialEvaluationAudit.pairing
def pairing (p q : Horizontal) : ℝ := p.1 * q.1 + gram p.2 q.2

-- Review role: SUPPORT | OctonionicRadialEvaluationAudit.scalarKernel
def scalarKernel (p q : Horizontal) : ℝ :=
  1 + weight p * weight q * pairing p q

-- Review role: SUPPORT | OctonionicRadialEvaluationAudit.feature
private def feature (p : Horizontal) : Fin 9 → ℝ :=
  Fin.cases 1 (fun i => weight p * coordinate p i)

-- Review role: SUPPORT | OctonionicRadialEvaluationAudit.feature_gram
private theorem feature_gram (p q : Horizontal) :
    (∑ i, feature p i * feature q i) = scalarKernel p q := by
  simp [feature, scalarKernel, pairing, coordinate, gram, Fin.sum_univ_succ]
  ring

-- Review role: SUPPORT | OctonionicRadialEvaluationAudit.evaluationLinear
private def evaluationLinear (p : Horizontal) : Carrier →ₗ[ℝ] Value where
  toFun v := ∑ i, feature p i • v i
  map_add' v w := by simp [smul_add, Finset.sum_add_distrib]
  map_smul' r v := by simp [Finset.smul_sum, smul_smul, mul_comm]

-- Review role: SUPPORT | OctonionicRadialEvaluationAudit.evaluation
def evaluation (p : Horizontal) : Carrier →L[ℝ] Value :=
  (evaluationLinear p).toContinuousLinearMap

-- Review role: SUPPORT | OctonionicRadialEvaluationAudit.insertionLinear
private def insertionLinear (p : Horizontal) : Value →ₗ[ℝ] Carrier where
  toFun v := WithLp.toLp 2 (fun i => feature p i • v)
  map_add' v w := by apply PiLp.ext; intro i; simp [smul_add]
  map_smul' r v := by apply PiLp.ext; intro i; simp [smul_smul, mul_comm]

-- Review role: SUPPORT | OctonionicRadialEvaluationAudit.insertion
def insertion (p : Horizontal) : Value →L[ℝ] Carrier :=
  (insertionLinear p).toContinuousLinearMap

-- Review role: SUPPORT | OctonionicRadialEvaluationAudit.evaluation_apply
private theorem evaluation_apply (p : Horizontal) (v : Carrier) :
    evaluation p v = ∑ i, feature p i • v i := rfl

-- Review role: SUPPORT | OctonionicRadialEvaluationAudit.insertion_apply
private theorem insertion_apply (p : Horizontal) (v : Value) (i : Fin 9) :
    insertion p v i = feature p i • v := rfl

-- Review role: MAIN | OctonionicRadialEvaluationAudit.evaluation_adjoint
theorem evaluation_adjoint (p : Horizontal) : (evaluation p).adjoint = insertion p := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro v w
  rw [PiLp.inner_apply, evaluation_apply, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [insertion_apply, real_inner_smul_left, real_inner_smul_right]

-- Review role: MAIN | OctonionicRadialEvaluationAudit.evaluation_contraction
theorem evaluation_contraction (p q : Horizontal) (v : Value) :
    evaluation p ((evaluation q).adjoint v) = scalarKernel p q • v := by
  rw [evaluation_adjoint, evaluation_apply]
  simp only [insertion_apply, smul_smul, ← Finset.sum_smul, feature_gram]

-- Review role: SUPPORT | OctonionicRadialEvaluationAudit.weight_sq
private theorem weight_sq (p : Horizontal) (hp : normSq p < 1) :
    weight p ^ 2 = (3 - 3 * normSq p + normSq p ^ 2) / (1 - normSq p) ^ 3 := by
  unfold weight
  apply Real.sq_sqrt
  apply div_nonneg
  · nlinarith [sq_nonneg (normSq p - 3 / 2)]
  · exact pow_nonneg (by linarith) _

-- Review role: MAIN | OctonionicRadialEvaluationAudit.evaluation_diagonal
theorem evaluation_diagonal (p : Horizontal) (hp : normSq p < 1) (v : Value) :
    evaluation p ((evaluation p).adjoint v) = ((1 - normSq p) ^ 3)⁻¹ • v := by
  rw [evaluation_contraction]
  congr 1
  have h : 1 - normSq p ≠ 0 := by linarith
  unfold scalarKernel
  rw [show pairing p p = normSq p by simp [pairing, normSq, pow_two], ← pow_two,
    weight_sq p hp]
  field_simp
  ring

-- Review role: MAIN | OctonionicRadialEvaluationAudit.evaluation_origin
theorem evaluation_origin (p : Horizontal) (v : Value) :
    evaluation 0 ((evaluation p).adjoint v) = v := by
  rw [evaluation_contraction]
  simp [scalarKernel, pairing, gram]

-- Review role: SUPPORT | OctonionicRadialEvaluationAudit.pair_norm_identity
private theorem pair_norm_identity (p q : Horizontal) :
    normSq (p + q) = normSq p + normSq q + 2 * pairing p q := by
  simp [normSq, pairing, gram, Fin.sum_univ_succ]
  ring

-- Review role: MAIN | OctonionicRadialEvaluationAudit.scalarKernel_invariant
theorem scalarKernel_invariant (L : Horizontal →ₗ[ℝ] Horizontal)
    (hnorm : ∀ x, normSq (L x) = normSq x) (p q : Horizontal) :
    scalarKernel (L p) (L q) = scalarKernel p q := by
  have hpq := hnorm (p + q)
  rw [map_add, pair_norm_identity, pair_norm_identity, hnorm, hnorm] at hpq
  have hpair : pairing (L p) (L q) = pairing p q := by linarith
  simp only [scalarKernel, weight, hnorm, hpair]

-- Review role: MAIN | OctonionicRadialEvaluationAudit.reference_covariance
theorem reference_covariance (b : Bool) (S : Value →ₗ[ℝ] Value)
    (p q : Horizontal) (v : Value) :
    evaluation (horizontalSymmetry b p) ((evaluation (horizontalSymmetry b q)).adjoint (S v)) =
      S (evaluation p ((evaluation q).adjoint v)) := by
  rw [evaluation_contraction, evaluation_contraction, map_smul]
  congr 1
  apply scalarKernel_invariant
  intro x
  exact congrArg (fun r => x.1 ^ 2 + r) (vertical_preserves_gram b x.2 x.2)

-- Review role: MAIN | OctonionicRadialEvaluationAudit.finite_gram_nonnegative
theorem finite_gram_nonnegative {ι : Type*} [Fintype ι] (p : ι → Horizontal) (v : ι → Value) :
    0 ≤ ∑ i, ∑ j, inner ℝ (v i) (evaluation (p i) ((evaluation (p j)).adjoint (v j))) := by
  have h := real_inner_self_nonneg (x := ∑ i, (evaluation (p i)).adjoint (v i))
  rw [sum_inner] at h
  simp only [inner_sum, ContinuousLinearMap.adjoint_inner_left] at h
  convert h using 1

-- Review role: SUPPORT | OctonionicRadialEvaluationAudit.weight_neg
private theorem weight_neg (q : Horizontal) : weight (-q) = weight q := by
  unfold weight
  congr 3 <;> simp [normSq, gram]

-- Review role: SUPPORT | OctonionicRadialEvaluationAudit.scalarKernel_opposite
private theorem scalarKernel_opposite (p q : Horizontal) :
    scalarKernel p q + scalarKernel p (-q) = 2 := by
  simp only [scalarKernel, weight_neg]
  simp [pairing, gram]
  ring

-- Review role: SUPPORT | OctonionicRadialEvaluationAudit.packet_row
private theorem packet_row (p : Horizontal) :
    (∑ b : Packet, coefficient b * scalarKernel p (probe b)) = 0 := by
  rw [Fintype.sum_option]
  simp only [coefficient, probe, Fintype.sum_prod_type, _root_.one_mul]
  have h0 : scalarKernel p 0 = 1 := by simp [scalarKernel, pairing, gram]
  rw [h0]
  have hh (a : Fin 8) :
      (∑ b : Bool, scalarKernel p (marker a (signRadius b))) = 2 := by
    rw [Fintype.sum_bool]
    change scalarKernel p ((1/2 : ℝ) • axis a) +
      scalarKernel p ((-1/2 : ℝ) • axis a) = 2
    rw [show (-1/2 : ℝ) • axis a = -((1/2 : ℝ) • axis a) by module]
    exact scalarKernel_opposite _ _
  simp_rw [hh]
  norm_num

-- Review role: MAIN | OctonionicRadialEvaluationAudit.packet_energy_zero
theorem packet_energy_zero :
    (∑ a : Packet, ∑ b : Packet,
      coefficient a * coefficient b * scalarKernel (probe a) (probe b)) = 0 := by
  simp_rw [mul_assoc, ← Finset.mul_sum, packet_row, mul_zero]
  exact Finset.sum_const_zero

-- Review role: SUPPORT | OctonionicRadialEvaluationAudit.pairing_marker_right
private theorem pairing_marker_right (p : Horizontal) (a : Fin 8) (t : ℝ) :
    pairing p (marker a t) = t * coordinate p a := by
  fin_cases a <;> simp [pairing, marker, axis, OctonionicCubicEndpoint.one,
    coordinate, gram, Fin.sum_univ_succ] <;> ring

-- Review role: SUPPORT | OctonionicRadialEvaluationAudit.pairing_comm
private theorem pairing_comm (p q : Horizontal) : pairing p q = pairing q p := by
  simp [pairing, gram, Fin.sum_univ_succ]
  ring

-- Review role: SUPPORT | OctonionicRadialEvaluationAudit.sample
def sample : Packet → Horizontal
  | none => 0
  | some (a,s) => marker a (if s then Real.sqrt (2/3) else -(Real.sqrt (2/3)))

-- Review role: SUPPORT | OctonionicRadialEvaluationAudit.mass
def mass : Packet → ℝ
  | none => 9/13
  | some _ => 1/52

-- Review role: SUPPORT | OctonionicRadialEvaluationAudit.sample_pair
private theorem sample_pair (p q : Horizontal) (a : Fin 8) :
    (∑ s : Bool, scalarKernel p (sample (some (a,s))) *
      scalarKernel (sample (some (a,s))) q) =
      2 + 52 * weight p * weight q * coordinate p a * coordinate q a := by
  have ht : Real.sqrt (2/3 : ℝ)^2 = 2/3 := Real.sq_sqrt (by norm_num)
  have hw (s : Bool) : weight (sample (some (a,s))) = Real.sqrt 39 := by
    have hn : normSq (sample (some (a,s))) = 2/3 := by
      cases s
      · change normSq (marker a (-Real.sqrt (2/3))) = 2/3
        rw [marker_normSq, neg_sq, ht]
      · change normSq (marker a (Real.sqrt (2/3))) = 2/3
        rw [marker_normSq, ht]
    unfold weight
    rw [hn]
    norm_num
  have hc : (Real.sqrt (39 : ℝ))^2 * (Real.sqrt (2/3 : ℝ))^2 = 26 := by
    rw [Real.sq_sqrt (by norm_num), ht]
    norm_num
  rw [Fintype.sum_bool]
  simp only [scalarKernel, hw]
  rw [pairing_comm (sample (some (a,true))) q,
    pairing_comm (sample (some (a,false))) q]
  simp only [sample, Bool.false_eq_true, ↓reduceIte, pairing_marker_right]
  linear_combination (2 * weight p * weight q * coordinate p a * coordinate q a) * hc

-- Review role: SUPPORT | OctonionicRadialEvaluationAudit.coefficient_sampling
private theorem coefficient_sampling (p q : Horizontal) :
    (∑ a : Packet, mass a * (scalarKernel p (sample a) * scalarKernel (sample a) q)) =
      scalarKernel p q := by
  rw [Fintype.sum_option]
  simp only [mass, sample, Fintype.sum_prod_type]
  have h0 : scalarKernel p 0 = 1 ∧ scalarKernel 0 q = 1 := by
    constructor <;> simp [scalarKernel, pairing, gram]
  rw [h0.1, h0.2]
  simp_rw [← Finset.mul_sum]
  have hh (a : Fin 8) :
      (∑ s : Bool, scalarKernel p (marker a (if s then Real.sqrt (2/3) else -Real.sqrt (2/3))) *
        scalarKernel (marker a (if s then Real.sqrt (2/3) else -Real.sqrt (2/3))) q) =
        2 + 52 * weight p * weight q * coordinate p a * coordinate q a := sample_pair p q a
  simp_rw [hh]
  simp [scalarKernel, pairing, coordinate, gram, Fin.sum_univ_succ]
  ring

-- Review role: SUPPORT | OctonionicRadialEvaluationAudit.finite_sampling_reproduction
private theorem finite_sampling_reproduction (p q : Horizontal) (v : Value) :
    (∑ a : Packet, mass a • evaluation p ((evaluation (sample a)).adjoint
      (evaluation (sample a) ((evaluation q).adjoint v)))) =
      evaluation p ((evaluation q).adjoint v) := by
  simp_rw [evaluation_contraction, smul_smul]
  rw [← Finset.sum_smul]
  congr 1
  simpa only [mul_assoc] using coefficient_sampling p q


open MeasureTheory

-- Review role: SUPPORT | OctonionicRadialEvaluationAudit.samplingMeasure
def samplingMeasure : Measure Horizontal :=
  ∑ a : Packet, ENNReal.ofReal (mass a) • Measure.dirac (sample a)

-- Review role: SUPPORT | OctonionicRadialEvaluationAudit.mass_nonneg
private theorem mass_nonneg (a : Packet) : 0 ≤ mass a := by
  cases a <;> norm_num [mass]

-- Review role: SUPPORT | OctonionicRadialEvaluationAudit.operatorKernel
def operatorKernel (p q : Horizontal) : Value →L[ℝ] Value :=
  evaluation p ∘L (evaluation q).adjoint

-- Review role: MAIN | OctonionicRadialEvaluationAudit.sampling_reproduction
theorem sampling_reproduction (p q : Horizontal) :
    Integrable (fun x => operatorKernel p x ∘L operatorKernel x q) samplingMeasure ∧
      (∫ x, operatorKernel p x ∘L operatorKernel x q ∂samplingMeasure) = operatorKernel p q := by
  have hi (a : Packet) : Integrable
      (fun x => operatorKernel p x ∘L operatorKernel x q)
      (ENNReal.ofReal (mass a) • Measure.dirac (sample a)) := by
    exact Integrable.smul_measure (ε := Value →L[ℝ] Value)
      (integrable_dirac (f := fun x => operatorKernel p x ∘L operatorKernel x q)
        (a := sample a) (by simp)) (c := ENNReal.ofReal (mass a)) (by simp)
  constructor
  · exact integrable_finset_sum_measure.mpr (fun a _ => hi a)
  · rw [samplingMeasure, integral_finset_sum_measure (fun a _ => hi a)]
    simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (mass_nonneg _)]
    apply ContinuousLinearMap.ext
    intro v
    simpa only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      operatorKernel, ContinuousLinearMap.comp_apply] using finite_sampling_reproduction p q v


end Drk.FPL.OctonionicRadialEvaluationAudit
