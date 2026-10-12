import Mathlib.Analysis.InnerProductSpace.Reproducing
import Drk.Papers.NoFreeParameters.RealEvaluationNormalizer

/-!
The real commutant of the COMPLETE evaluation-energy family in a scalar
complex RKHS. A normalized origin and one nonreal kernel value force every
real-linear common commutant to be one complex scalar on the whole space.
No finite-dimensional subcarrier, continuity of the tested map, or assumed
preservation of its scalar lines is needed. The proof identifies all point
evaluations directly; the RKHS injection then identifies the full vector.

The supplied RKHS is complex-valued. This calculation does not derive that
scalar value space for an arbitrary geometric candidate. Similarly, the
normalizer conclusion requires transport of this same full local family,
with onto labels and nonzero real weights; global norm preservation alone
does not supply that law. No H/O exclusion or generic Realizes supplier is
asserted here.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.KernelEvaluationCommutant

open scoped InnerProductSpace

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]

/-- The actual bounded point-evaluation map of the supplied RKHS. -/
-- Review role: SUPPORT | KernelEvaluationCommutant.evaluation
def evaluation (x : X) : H →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj x).comp (RKHS.coeCLM ℂ)

/-- Local evaluation energy is the adjoint composite E_x* E_x. -/
-- Review role: SUPPORT | KernelEvaluationCommutant.energy
def energy (x : X) : H →L[ℂ] H :=
  (evaluation (H := H) x).adjoint.comp (evaluation x)

-- Review role: BRIDGE | KernelEvaluationCommutant.energy_apply
theorem energy_apply (x : X) (f : H) :
    energy x f = f x • RKHS.kerFun H x 1 := by
  change RKHS.kerFun H x (f x) = _
  simpa only [smul_eq_mul, mul_one] using
    (RKHS.kerFun H x).map_smul (f x) (1 : ℂ)

private theorem section_reverse (x y : X) :
    RKHS.kernel H y x 1 = star (RKHS.kernel H x y 1) := by
  have h := inner_conj_symm (𝕜 := ℂ) (RKHS.kerFun H y 1) (RKHS.kerFun H x 1)
  simpa only [RKHS.kerFun_inner, RKHS.kerFun_apply, RCLike.inner_apply,
    map_one, mul_one] using h.symm

/-- One-sided origin normalization supplies its reverse by Hermitian symmetry. -/
-- Review role: BRIDGE | KernelEvaluationCommutant.origin_reverse
theorem origin_reverse (o : X) (hzero : ∀ x, RKHS.kernel H x o 1 = 1) (x : X) :
    RKHS.kernel H o x 1 = 1 := by
  rw [section_reverse, hzero, star_one]

variable [Module ℝ H] [IsScalarTower ℝ ℂ H]

private def scalarReadout (o : X) (T : H →ₗ[ℝ] H) : ℂ →ₗ[ℝ] ℂ where
  toFun c := (T (c • RKHS.kerFun H o 1)) o
  map_add' c d := by simp [add_smul, map_add, RKHS.coe_add]
  map_smul' a c := by
    change (T ((a • c) • RKHS.kerFun H o 1)) o =
      a • (T (c • RKHS.kerFun H o 1)) o
    rw [smul_assoc, map_smul, ← IsScalarTower.algebraMap_smul ℂ a,
      RKHS.coe_smul]
    rfl

private theorem real_linear_formula (A : ℂ →ₗ[ℝ] ℂ) (c : ℂ) :
    A c = (c.re : ℂ) * A 1 + (c.im : ℂ) * A Complex.I := by
  have hc : c = c.re • (1 : ℂ) + c.im • Complex.I := by
    simp [Complex.real_smul]
  conv_lhs => rw [hc]
  rw [map_add, map_smul, map_smul]
  simp only [Complex.real_smul]

private theorem scalar_formula_of_nonreal (A : ℂ →ₗ[ℝ] ℂ) (α : ℂ)
    (hα : α.im ≠ 0) (h : A α = α * A 1) (c : ℂ) : A c = A 1 * c := by
  have hi : A Complex.I = Complex.I * A 1 := by
    rw [real_linear_formula] at h
    conv_rhs at h => rw [← Complex.re_add_im α]
    have hm : (α.im : ℂ) * (A Complex.I - Complex.I * A 1) = 0 := by
      linear_combination h
    have hz : A Complex.I - Complex.I * A 1 = 0 :=
      (mul_eq_zero.mp hm).resolve_left (by exact_mod_cast hα)
    exact sub_eq_zero.mp hz
  rw [real_linear_formula, hi]
  conv_rhs => rw [← Complex.re_add_im c]
  ring

/-- The full scalar RKHS common commutant, with no finite-rank or boundedness
premise on T. Evaluation commutation derives its scalar action everywhere. -/
-- Review role: MAIN | KernelEvaluationCommutant.commutant_scalar
theorem commutant_scalar (o : X)
    (hzero : ∀ x, RKHS.kernel H x o 1 = 1)
    (hnonreal : ∃ x y, (RKHS.kernel H x y 1).im ≠ 0)
    (T : H →ₗ[ℝ] H)
    (hcomm : ∀ x f, T (energy x f) = energy x (T f)) :
    ∃ a : ℂ, ∀ f, T f = a • f := by
  let A := scalarReadout o T
  have ho (x : X) : (RKHS.kerFun H x 1) o = 1 := by
    rw [RKHS.kerFun_apply, origin_reverse o hzero]
  have henergy (x : X) (c : ℂ) :
      energy x (c • RKHS.kerFun H o 1) = c • RKHS.kerFun H x 1 := by
    rw [energy_apply, RKHS.coe_smul, Pi.smul_apply, RKHS.kerFun_apply,
      hzero, smul_eq_mul, mul_one]
  have hconstant (c : ℂ) : T (c • RKHS.kerFun H o 1) = A c • RKHS.kerFun H o 1 := by
    have h := hcomm o (c • RKHS.kerFun H o 1)
    rw [henergy, energy_apply] at h
    exact h
  have hsection (x : X) (c : ℂ) :
      T (c • RKHS.kerFun H x 1) = A c • RKHS.kerFun H x 1 := by
    rw [← henergy x c, hcomm, hconstant, henergy]
  have heval (f : H) (x : X) : (T f) x = A (f x) := by
    have h := hcomm x f
    rw [energy_apply, hsection, energy_apply] at h
    have hread := congrArg (fun g : H => g o) h
    simpa only [RKHS.coe_smul, Pi.smul_apply, ho, smul_eq_mul, mul_one] using hread.symm
  have hoverlap (x y : X) : A (RKHS.kernel H x y 1) = RKHS.kernel H x y 1 * A 1 := by
    have h := hsection y 1
    rw [one_smul] at h
    have hx := congrArg (fun g : H => g x) h
    dsimp only at hx
    rw [heval, RKHS.kerFun_apply] at hx
    simpa only [RKHS.coe_smul, Pi.smul_apply, RKHS.kerFun_apply, smul_eq_mul,
      mul_comm] using hx
  obtain ⟨x, y, hxy⟩ := hnonreal
  have hA (c : ℂ) : A c = A 1 * c :=
    scalar_formula_of_nonreal A _ hxy (hoverlap x y) c
  refine ⟨A 1, fun f => RKHS.ext fun x => ?_⟩
  rw [heval, hA, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul]

omit [Module ℝ H] [IsScalarTower ℝ ℂ H] in
/-- The converse commutation law is automatic for each complex scalar. -/
-- Review role: BRIDGE | KernelEvaluationCommutant.scalar_commutes_energy
theorem scalar_commutes_energy (a : ℂ) (x : X) (f : H) :
    a • energy x f = energy x (a • f) := (energy x).map_smul a f |>.symm

/-- Normalizing the complete RKHS local energy family forces one global
complex-linear or conjugate-linear category, even in infinite dimension. -/
-- Review role: MAIN | KernelEvaluationCommutant.normalizer_complex_or_conjugate
theorem normalizer_complex_or_conjugate (o : X)
    (hzero : ∀ x, RKHS.kernel H x o 1 = 1)
    (hnonreal : ∃ x y, (RKHS.kernel H x y 1).im ≠ 0)
    (U : H ≃ₗ[ℝ] H) (e : X → X) (he : Function.Surjective e)
    (a : X → ℝ) (ha : ∀ x, a x ≠ 0)
    (htransport : ∀ x f, U (energy x f) = a x • energy (e x) (U f)) :
    (∀ c : ℂ, ∀ f, U (c • f) = c • U f) ∨
      (∀ c : ℂ, ∀ f, U (c • f) = star c • U f) := by
  have hk : RKHS.kerFun H o 1 ≠ 0 := by
    intro hz
    have h := congrArg (fun f : H => f o) hz
    dsimp only at h
    rw [RKHS.kerFun_apply, hzero, RKHS.coe_zero, Pi.zero_apply] at h
    exact one_ne_zero h
  letI : Nontrivial H := ⟨⟨RKHS.kerFun H o 1, 0, hk⟩⟩
  exact RealEvaluationNormalizer.complex_or_conjugate
    (fun x => (energy (H := H) x).toLinearMap)
    (commutant_scalar o hzero hnonreal) U e he a ha htransport

end Drk.FPL.KernelEvaluationCommutant
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
