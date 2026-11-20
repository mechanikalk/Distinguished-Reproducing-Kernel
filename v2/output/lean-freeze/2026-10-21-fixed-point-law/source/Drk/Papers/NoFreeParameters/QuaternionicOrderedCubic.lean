import Drk.Papers.NoFreeParameters.QuaternionicEvaluationPair
import Drk.Papers.NoFreeParameters.EvaluationNullspaceTransport

/-!
The ordered quaternionic cubic is a positive, full-quaternion-valued kernel:
its four weighted monomials give an actual evaluation/adjoint realization.
It agrees with the scalar cubic on a commuting slice. This avoids the
positivity failure of the pointwise quaternionic cube, but it fails a genuine
quaternionic boundary isotropy: right multiplication by minus i.

The obstruction below uses only two evaluation nullspaces and the SAME real
Hilbert metric. It permits arbitrary real value-fiber transports; no complex
linearity or scalar phase multiplier is imposed. It excludes this particular
ordered extension with that boundary symmetry, not every H/O realization of
the full reproductive datum. The geometric identification of a candidate's
maintained kernel with this ordered extension is not inferred here.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.QuaternionicOrderedCubic

open Quaternion
open scoped RealInnerProductSpace

-- Review role: SUPPORT | QuaternionicOrderedCubic.Carrier
abbrev Carrier := PiLp 2 (fun _ : Fin 4 => ℍ)

-- Review role: SUPPORT | QuaternionicOrderedCubic.feature
def feature (q : ℍ) : Fin 4 → ℍ :=
  ![1, Real.sqrt 3 • q, Real.sqrt 3 • q ^ 2, q ^ 3]

/-- Ordered powers retain all quaternionic coefficients. -/
-- Review role: SUPPORT | QuaternionicOrderedCubic.kernel
def kernel (q r : ℍ) : ℍ :=
  1 + (3 : ℝ) • (q * star r) + (3 : ℝ) • (q ^ 2 * star r ^ 2) + q ^ 3 * star r ^ 3

private def evaluationLinear (q : ℍ) : Carrier →ₗ[ℝ] ℍ where
  toFun v := ∑ i, feature q i * v i
  map_add' v w := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a v := by simp [Finset.smul_sum]

-- Review role: SUPPORT | QuaternionicOrderedCubic.evaluation
def evaluation (q : ℍ) : Carrier →L[ℝ] ℍ :=
  ⟨evaluationLinear q, (evaluationLinear q).continuous_of_finiteDimensional⟩

private def insertionLinear (q : ℍ) : ℍ →ₗ[ℝ] Carrier where
  toFun v := WithLp.toLp 2 (fun i => star (feature q i) * v)
  map_add' v w := by apply PiLp.ext; intro i; simp [mul_add]
  map_smul' a v := by apply PiLp.ext; intro i; simp

-- Review role: SUPPORT | QuaternionicOrderedCubic.insertion
def insertion (q : ℍ) : ℍ →L[ℝ] Carrier :=
  ⟨insertionLinear q, (insertionLinear q).continuous_of_finiteDimensional⟩

private theorem evaluation_apply (q : ℍ) (v : Carrier) :
    evaluation q v = ∑ i, feature q i * v i := rfl

private theorem insertion_apply (q v : ℍ) (i : Fin 4) :
    insertion q v i = star (feature q i) * v := rfl

private theorem inner_mul_left (q v w : ℍ) :
    inner ℝ (star q * v) w = inner ℝ v (q * w) := by
  simp [Quaternion.inner_def]
  ring

-- Review role: MAIN | QuaternionicOrderedCubic.evaluation_adjoint
theorem evaluation_adjoint (q : ℍ) : (evaluation q).adjoint = insertion q := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro v w
  change inner ℝ (insertion q v) w = inner ℝ v (evaluation q w)
  rw [PiLp.inner_apply, evaluation_apply, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact inner_mul_left (feature q i) v (w i)

private theorem feature_contraction (q r : ℍ) :
    (∑ i, feature q i * star (feature r i)) = kernel q r := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp [feature, kernel, Fin.sum_univ_four, smul_smul, hs, star_pow]

-- Review role: MAIN | QuaternionicOrderedCubic.evaluation_contraction
theorem evaluation_contraction (q r v : ℍ) :
    evaluation q ((evaluation r).adjoint v) = kernel q r * v := by
  rw [evaluation_adjoint, evaluation_apply]
  simp only [insertion_apply, ← mul_assoc, ← Finset.sum_mul]
  rw [feature_contraction]

-- Review role: MAIN | QuaternionicOrderedCubic.finite_gram_nonnegative
theorem finite_gram_nonnegative {ι : Type*} [Fintype ι] (q v : ι → ℍ) :
    0 ≤ ∑ i, ∑ j, inner ℝ (v i) (kernel (q i) (q j) * v j) := by
  have h : (∑ i, ∑ j, inner ℝ (v i)
      (evaluation (q i) ((evaluation (q j)).adjoint (v j)))) =
        ‖∑ i, (evaluation (q i)).adjoint (v i)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [sum_inner, inner_sum, ContinuousLinearMap.adjoint_inner_left]
    exact Finset.sum_comm
  simp_rw [evaluation_contraction] at h
  rw [h]
  positivity

-- Review role: MAIN | QuaternionicOrderedCubic.kernel_on_commuting_slice
theorem kernel_on_commuting_slice (q r : ℍ) (h : Commute q (star r)) :
    kernel q r = (1 + q * star r) ^ 3 := by
  have h2 := h.mul_pow 2
  have h3 := h.mul_pow 3
  rw [kernel, ← h2, ← h3]
  norm_cast
  noncomm_ring

private theorem kernel_star (q r : ℍ) : star (kernel q r) = kernel r q := by
  simp [kernel, star_pow]

/-- The raw local Gram is the actual evaluation adjoint followed by evaluation. -/
-- Review role: SUPPORT | QuaternionicOrderedCubic.energy
def energy (q : ℍ) : Carrier →L[ℝ] Carrier :=
  ReproductiveAdjointCovariance.gram (evaluation q)

private theorem energy_apply (q : ℍ) (v : Carrier) :
    energy q v = (evaluation q).adjoint (evaluation q v) := rfl

/-- This scalar triple invariant cannot change under ANY real isometric
transport of both evaluation nullspaces with equal diagonal weights. -/
-- Review role: MAIN | QuaternionicOrderedCubic.energy_triple
theorem energy_triple (q r : ℍ) (v : Carrier) :
    energy q (energy r (energy q v)) = normSq (kernel q r) • energy q v := by
  simp only [energy_apply, evaluation_contraction]
  rw [← kernel_star q r, ← mul_assoc, self_mul_star]
  rw [Quaternion.coe_mul_eq_smul, map_smul]

-- Review role: SUPPORT | QuaternionicOrderedCubic.firstProbe
def firstProbe : ℍ := ⟨1 / 2, 0, 0, 0⟩
-- Review role: SUPPORT | QuaternionicOrderedCubic.secondProbe
def secondProbe : ℍ := ⟨0, 0, 1 / 2, 0⟩
-- Review role: SUPPORT | QuaternionicOrderedCubic.firstMoved
def firstMoved : ℍ := ⟨0, -1 / 2, 0, 0⟩
-- Review role: SUPPORT | QuaternionicOrderedCubic.secondMoved
def secondMoved : ℍ := ⟨0, 0, 0, 1 / 2⟩

/-- This is the existing full boundary action: its horizontal real Gram is
preserved and its vector-valued bracket transforms by the existing vertical
action. It fixes the origin; it need not fix every content vector. -/
-- Review role: MAIN | QuaternionicOrderedCubic.probe_transport
theorem probe_transport :
    let u := QuaternionicGeneratorContraction.iUnit
    let h : normSq u = 1 := by norm_num [u, QuaternionicGeneratorContraction.iUnit,
      Quaternion.normSq_def']
    QuaternionicBoundaryObstruction.horizontalAction 1 u h (fun _ => firstProbe) =
      (fun _ => firstMoved) ∧
    QuaternionicBoundaryObstruction.horizontalAction 1 u h (fun _ => secondProbe) =
      (fun _ => secondMoved) := by
  dsimp
  constructor <;> funext i <;> apply Quaternion.ext <;>
    norm_num [QuaternionicBoundaryObstruction.horizontalAction,
      QuaternionicGeneratorContraction.iUnit, firstProbe, secondProbe, firstMoved, secondMoved]

-- Review role: MAIN | QuaternionicOrderedCubic.probe_readings
theorem probe_readings :
    normSq (kernel firstProbe secondProbe) = 4913 / 4096 ∧
    normSq (kernel firstMoved secondMoved) = 8177 / 4096 ∧
    kernel firstProbe firstProbe = (125 / 64 : ℝ) ∧
    kernel secondProbe secondProbe = (125 / 64 : ℝ) ∧
    kernel firstMoved firstMoved = (125 / 64 : ℝ) ∧
    kernel secondMoved secondMoved = (125 / 64 : ℝ) := by
  norm_num [kernel, firstProbe, secondProbe, firstMoved, secondMoved,
    Quaternion.normSq_def', pow_succ, Quaternion.ext_iff, ← Quaternion.coe_div]

private theorem coisometry_of_diagonal (q : ℍ)
    (hq : kernel q q = (125 / 64 : ℝ)) :
    (evaluation q).comp (evaluation q).adjoint =
      (125 / 64 : ℝ) • ContinuousLinearMap.id ℝ ℍ := by
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.comp_apply, evaluation_contraction, hq]
  exact Quaternion.coe_mul_eq_smul _ _

private theorem energy_nonzero (q : ℍ) : energy q ≠ 0 := by
  intro hz
  let v : Carrier := WithLp.toLp 2 ![1, 0, 0, 0]
  have he : evaluation q v = 1 := by simp [v, evaluation_apply, feature, Fin.sum_univ_four]
  have h := congrArg (fun T : Carrier →L[ℝ] Carrier => T v 0) hz
  simp only [energy_apply, evaluation_adjoint, he, insertion_apply,
    ContinuousLinearMap.zero_apply, PiLp.zero_apply, feature, Matrix.cons_val_zero,
    star_one, mul_one] at h
  exact one_ne_zero h

/-- Two actual nullspaces already exclude any real Hilbert lift of this
boundary rotation. No formula or scalar category for the value action occurs
among the premises. -/
-- Review role: MAIN | QuaternionicOrderedCubic.no_real_isometric_two_fiber_transport
theorem no_real_isometric_two_fiber_transport (U : Carrier ≃ₗᵢ[ℝ] Carrier)
    (hfirst : ∀ v, evaluation firstProbe v = 0 ↔ evaluation firstMoved (U v) = 0)
    (hsecond : ∀ v, evaluation secondProbe v = 0 ↔ evaluation secondMoved (U v) = 0) :
    False := by
  obtain ⟨hab, hcd, haa, hbb, hcc, hdd⟩ := probe_readings
  have hu (q r : ℍ) (hq : kernel q q = (125 / 64 : ℝ))
      (hr : kernel r r = (125 / 64 : ℝ))
      (hf : ∀ v, evaluation q v = 0 ↔ evaluation r (U v) = 0) (v : Carrier) :
      U (energy q v) = energy r (U v) := by
    have hh := EvaluationNullspaceTransport.energy_transport_of_nullspace
      (evaluation q) (evaluation r) U (125 / 64) (125 / 64)
      (by norm_num) (by norm_num) (coisometry_of_diagonal q hq)
      (coisometry_of_diagonal r hr) hf v
    norm_num only [div_self (by norm_num : (125 / 64 : ℝ) ≠ 0), one_smul] at hh
    exact hh
  have ha := hu firstProbe firstMoved haa hcc hfirst
  have hb := hu secondProbe secondMoved hbb hdd hsecond
  have hval (v : Carrier) :
      (4913 / 4096 : ℝ) • energy firstMoved (U v) =
        (8177 / 4096 : ℝ) • energy firstMoved (U v) := by
    calc
      _ = U (energy firstProbe (energy secondProbe (energy firstProbe v))) := by
        rw [energy_triple, hab, map_smul, ha]
      _ = energy firstMoved (energy secondMoved (energy firstMoved (U v))) := by
        rw [ha, hb, ha]
      _ = _ := by rw [energy_triple, hcd]
  have hz : energy firstMoved = 0 := by
    apply ContinuousLinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := U.surjective w
    have hh := sub_eq_zero.mpr (hval v)
    rw [← sub_smul] at hh
    exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
  exact energy_nonzero firstMoved hz

end Drk.FPL.QuaternionicOrderedCubic
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
