import Drk.Papers.NoFreeParameters.QuaternionicEvaluationPair
import Mathlib.Tactic.NoncommRing

/-!
Actual compact quaternionic horizontal matrices and both diagonal isotropy
factors. The block commutators are calculated over H, without choosing C.

On the SAME real coefficient carrier used by `QuaternionicEvaluationPair`,
evaluation is `E_q(c₀,c₁)=c₀+q c₁`. Hence coefficient isotropy `diag(a,b)`
transports its label by `a q b⁻¹` and its value by left multiplication by a.
This is the dual evaluation-label convention, not the homogeneous point
coordinate `c₁ c₀⁻¹`, which transports by `b q a⁻¹`.

The second factor acts trivially on the origin evaluation quotient but acts
nontrivially on the carrier and on nearby labels. Its omission is therefore
not justified by origin quotient data alone. These are actual finite
evaluation and Lie-bracket calculations, not a full reproductive solution
or an exhaustive isotropy representation classification.
-/

noncomputable section
namespace Drk.FPL.QuaternionicCompactIsotropy

open Quaternion QuaternionicGeneratorContraction QuaternionicEvaluationPair

-- Review role: SUPPORT | QuaternionicCompactIsotropy.horizontal
def horizontal (x : ℍ) : Matrix (Fin 2) (Fin 2) ℍ :=
  !![0, -star x; x, 0]

-- Review role: SUPPORT | QuaternionicCompactIsotropy.blockBracket
def blockBracket (x y : ℍ) : Matrix (Fin 2) (Fin 2) ℍ :=
  horizontal x * horizontal y - horizontal y * horizontal x

-- Review role: MAIN | QuaternionicCompactIsotropy.horizontal_skew
theorem horizontal_skew (x : ℍ) : (horizontal x).conjTranspose = -horizontal x := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [horizontal, Matrix.conjTranspose_apply]

-- Review role: MAIN | QuaternionicCompactIsotropy.bracket_formula
theorem bracket_formula (x y : ℍ) :
    blockBracket x y =
      !![star y * x - star x * y, 0; 0, y * star x - x * star y] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [blockBracket, horizontal] <;>
    noncomm_ring

-- Review role: MAIN | QuaternionicCompactIsotropy.bracket_one_i
theorem bracket_one_i : blockBracket 1 iUnit =
    !![(-2 : ℝ) • iUnit, 0; 0, (2 : ℝ) • iUnit] := by
  rw [bracket_formula]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Quaternion.ext <;> norm_num [iUnit]

-- Review role: MAIN | QuaternionicCompactIsotropy.bracket_j_k
theorem bracket_j_k : blockBracket jUnit kUnit =
    !![(2 : ℝ) • iUnit, 0; 0, (2 : ℝ) • iUnit] := by
  rw [bracket_formula]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Quaternion.ext <;>
    norm_num [iUnit, jUnit, kUnit]

/-- Both diagonal factors arise from the calculated horizontal brackets. -/
-- Review role: MAIN | QuaternionicCompactIsotropy.separate_factors
theorem separate_factors :
    blockBracket jUnit kUnit - blockBracket 1 iUnit =
      !![(4 : ℝ) • iUnit, 0; 0, 0] ∧
    blockBracket jUnit kUnit + blockBracket 1 iUnit =
      !![0, 0; 0, (4 : ℝ) • iUnit] := by
  rw [bracket_one_i, bracket_j_k]
  constructor <;> apply Matrix.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    apply Quaternion.ext <;> norm_num [iUnit]

/-- Diagonal coefficient action, real-linear on the existing real Hilbert
carrier. No value scalar is discarded or compressed. -/
-- Review role: SUPPORT | QuaternionicCompactIsotropy.isotropy
def isotropy (a b : ℍ) : Carrier →ₗ[ℝ] Carrier where
  toFun v := WithLp.toLp 2 ![a * v 0, b * v 1]
  map_add' v w := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [mul_add]
  map_smul' t v := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp

/-- This real carrier map is the action of the displayed quaternionic
diagonal matrix, including those obtained from the commutators above. -/
-- Review role: BRIDGE | QuaternionicCompactIsotropy.isotropy_matrix
theorem isotropy_matrix (a b : ℍ) (v : Carrier) :
    isotropy a b v = WithLp.toLp 2
      ((!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℍ).mulVec (WithLp.ofLp v)) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [isotropy, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

-- Review role: MAIN | QuaternionicCompactIsotropy.isotropy_norm
theorem isotropy_norm (a b : ℍ) (ha : normSq a = 1) (hb : normSq b = 1)
    (v : Carrier) : ‖isotropy a b v‖ = ‖v‖ := by
  have hna : ‖a‖ = 1 := by rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, ha]; norm_num
  have hnb : ‖b‖ = 1 := by rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, hb]; norm_num
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner,
    PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [isotropy, hna, hnb]

/-- Exact transport of the actual evaluation, including its value action. -/
-- Review role: MAIN | QuaternionicCompactIsotropy.evaluation_transport
theorem evaluation_transport (a b q : ℍ) (hb : normSq b = 1) (v : Carrier) :
    evaluation (a * q * star b) (isotropy a b v) = a * evaluation q v := by
  have hb' : star b * b = 1 := by rw [star_mul_self, hb]; rfl
  change a * v 0 + (a * q * star b) * (b * v 1) = a * (v 0 + q * v 1)
  calc
    _ = a * v 0 + (a * q) * ((star b * b) * v 1) := by noncomm_ring
    _ = _ := by rw [hb']; simp only [one_mul]; noncomm_ring

-- Review role: BRIDGE | QuaternionicCompactIsotropy.origin_evaluation
theorem origin_evaluation (a b : ℍ) (v : Carrier) :
    evaluation 0 (isotropy a b v) = a * evaluation 0 v := by
  change a * v 0 + 0 * (b * v 1) = a * (v 0 + 0 * v 1)
  simp

/-- Compressing the same diagonal carrier action with the calculated
evaluation adjoint recovers the first isotropy factor exactly. -/
-- Review role: MAIN | QuaternionicCompactIsotropy.origin_adjoint_compression
theorem origin_adjoint_compression (a b v : ℍ) :
    evaluation 0 (isotropy a b ((evaluation 0).adjoint v)) = a * v := by
  rw [origin_evaluation, evaluation_diagonal]
  simp

-- Review role: MAIN | QuaternionicCompactIsotropy.origin_zero_fiber
theorem origin_zero_fiber (a b : ℍ) (ha : a ≠ 0) (v : Carrier) :
    evaluation 0 (isotropy a b v) = 0 ↔ evaluation 0 v = 0 := by
  rw [origin_evaluation, mul_eq_zero]
  simp [ha]

/-- The quotient is identified by the actual surjective origin evaluation. -/
-- Review role: SUPPORT | QuaternionicCompactIsotropy.originReadout
def originReadout : (Carrier ⧸ (evaluation 0).ker) ≃ₗ[ℝ] ℍ :=
  (evaluation 0).toLinearMap.quotKerEquivOfSurjective (evaluation_surjective 0)

-- Review role: MAIN | QuaternionicCompactIsotropy.origin_quotient_action
theorem origin_quotient_action (a b : ℍ) (v : Carrier) :
    originReadout (Submodule.Quotient.mk (isotropy a b v)) =
      a * originReadout (Submodule.Quotient.mk v) := by
  exact origin_evaluation a b v

/-- Invisible at the origin quotient does not mean absent from the carrier. -/
-- Review role: DIAGNOSTIC | QuaternionicCompactIsotropy.second_factor_visible
theorem second_factor_visible :
    isotropy 1 iUnit (WithLp.toLp 2 (![0, 1] : Fin 2 → ℍ)) ≠
      WithLp.toLp 2 (![0, 1] : Fin 2 → ℍ) ∧
    (∀ v : Carrier, originReadout (Submodule.Quotient.mk (isotropy 1 iUnit v)) =
      originReadout (Submodule.Quotient.mk v)) := by
  constructor
  · intro h
    have hi := congrArg (fun v : Carrier => (v 1).imI) h
    norm_num [isotropy, iUnit] at hi
  · intro v
    rw [origin_quotient_action, one_mul]

end Drk.FPL.QuaternionicCompactIsotropy
