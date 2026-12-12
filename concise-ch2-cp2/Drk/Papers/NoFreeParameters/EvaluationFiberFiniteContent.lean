import Drk.Papers.NoFreeParameters.KernelEvaluationCommutant
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
Transport of every evaluation zero fiber from two actual finite-section
tests per label. At a normalized origin the residual
`k_y - K(x,y) k_o` vanishes at x. Vanishing of the transported residual and
its i multiple determines the complete real-linear evaluation readout by
density. No complex scalar law or pullback formula for the transport is
assumed. For a real isometry equivalence, surjectivity on the full carrier
makes the calculated scalar readout onto; real dimension two then makes it
injective, so the one-way finite tests give equivalence of zero fibers.

The two tests use the actual complex scalar RKHS as a real carrier. They do
not derive that value space for a field-neutral candidate, and their finite
cancellations must still be calculated for each proposed transport. In
particular neither Gram preservation alone nor abstract Realizes supplies
these cancellations. No spatial derivative or limit differentiation occurs.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.EvaluationFiberFiniteContent

open KernelEvaluationCommutant

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]
local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
local instance : IsScalarTower ℝ ℂ H where
  smul_assoc r c v := by
    change ((r : ℂ) * c) • v = (r : ℂ) • c • v
    exact mul_smul _ _ _

omit [CompleteSpace H] in
private theorem real_map_complex_smul (L : H →L[ℝ] ℂ) (c : ℂ) (v : H) :
    L (c • v) = c.re • L v + c.im • L (Complex.I • v) := by
  have hc : c • v = c.re • v + c.im • (Complex.I • v) := by
    rw [← IsScalarTower.algebraMap_smul ℂ c.re,
      ← IsScalarTower.algebraMap_smul ℂ c.im, smul_smul, ← add_smul]
    exact congrArg (fun a : ℂ => a • v) (Complex.re_add_im c).symm
  rw [hc, map_add, map_smul, map_smul]

/-- The real and imaginary copies of all evaluation sections determine a
continuous real-linear functional on the complete RKHS. -/
-- Review role: BRIDGE | EvaluationFiberFiniteContent.real_functional_eq_zero_of_section_pairs
theorem real_functional_eq_zero_of_section_pairs (L : H →L[ℝ] ℂ)
    (hreal : ∀ y, L (RKHS.kerFun H y 1) = 0)
    (himag : ∀ y, L (Complex.I • RKHS.kerFun H y 1) = 0) : L = 0 := by
  let S : Submodule ℂ H := {
    carrier := {v | ∀ c : ℂ, L (c • v) = 0}
    zero_mem' := by simp
    add_mem' := by
      intro v w hv hw c
      rw [smul_add, map_add, hv, hw, add_zero]
    smul_mem' := by
      intro c v hv d
      rw [smul_smul, hv] }
  have hsclosed : IsClosed (S : Set H) := by
    change IsClosed {v : H | ∀ c : ℂ, L (c • v) = 0}
    have hc := isClosed_iInter fun c : ℂ =>
      isClosed_eq (L.continuous.comp
        ((continuous_const : Continuous (fun _ : H => c)).smul continuous_id))
        (continuous_const : Continuous (fun _ : H => (0 : ℂ)))
    convert hc using 1
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Function.comp_apply, id_eq]
  have hspan : Submodule.span ℂ {RKHS.kerFun H y c | (y : X) (c : ℂ)} ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, c, rfl⟩ d
    have hc : RKHS.kerFun H y c = c • RKHS.kerFun H y 1 := by
      simpa using (RKHS.kerFun H y).map_smul c (1 : ℂ)
    rw [hc, smul_smul, real_map_complex_smul, hreal, himag]
    simp
  have htop : (⊤ : Submodule ℂ H) ≤ S := by
    rw [← RKHS.kerFun_dense (𝕜 := ℂ) (H := H) (X := X) (V := ℂ)]
    exact Submodule.topologicalClosure_minimal _ hspan hsclosed
  apply ContinuousLinearMap.ext
  intro v
  simpa only [one_smul, ContinuousLinearMap.zero_apply] using
    (htop (Submodule.mem_top : v ∈ (⊤ : Submodule ℂ H))) (1 : ℂ)

/-- A two-section presentation whose value at x is zero under the actual
origin normalization. -/
-- Review role: SUPPORT | EvaluationFiberFiniteContent.residual
def residual (o x y : X) : H :=
  RKHS.kerFun H y 1 - RKHS.kernel H x y 1 • RKHS.kerFun H o 1

-- Review role: BRIDGE | EvaluationFiberFiniteContent.residual_vanishes
theorem residual_vanishes (o : X) (hzero : ∀ x, RKHS.kernel H x o 1 = 1)
    (x y : X) : residual (H := H) o x y x = 0 := by
  simp [residual, RKHS.kerFun_apply, hzero]

private def residualMap (o x : X) : H →L[ℂ] H :=
  ContinuousLinearMap.id ℂ H - (RKHS.kerFun H o).comp (evaluation x)

private theorem residualMap_apply (o x : X) (f : H) :
    residualMap o x f = f - f x • RKHS.kerFun H o 1 := by
  change f - RKHS.kerFun H o (f x) = _
  congr 1
  simpa using (RKHS.kerFun H o).map_smul (f x) (1 : ℂ)

/-- The value-side map is calculated from images of constant sections; it
is not a prescribed phase multiplier or assumed scalar category. -/
-- Review role: SUPPORT | EvaluationFiberFiniteContent.valueMap
def valueMap (o : X) (T : H →L[ℝ] H) (y : X) : ℂ →L[ℝ] ℂ :=
  ((evaluation y).restrictScalars ℝ).comp
    (T.comp ((RKHS.kerFun H o).restrictScalars ℝ))

/-- Two finite residual tests per label identify the transported evaluation
of every section. Completeness is used only through dense RKHS sections. -/
-- Review role: MAIN | EvaluationFiberFiniteContent.evaluation_factorization_of_finite_tests
theorem evaluation_factorization_of_finite_tests (o x y : X) (T : H →L[ℝ] H)
    (hreal : ∀ w, (T (residual (H := H) o x w)) y = 0)
    (himag : ∀ w, (T (Complex.I • residual (H := H) o x w)) y = 0) (f : H) :
    (T f) y = valueMap o T y (f x) := by
  let L : H →L[ℝ] ℂ := ((evaluation y).restrictScalars ℝ).comp
    (T.comp ((residualMap o x).restrictScalars ℝ))
  have hr (w : X) : residualMap o x (RKHS.kerFun H w 1) =
      residual (H := H) o x w := by
    rw [residualMap_apply, RKHS.kerFun_apply]
    rfl
  have hz : L = 0 := real_functional_eq_zero_of_section_pairs L
    (fun w => by change (T (residualMap o x (RKHS.kerFun H w 1))) y = 0; rw [hr]; exact hreal w)
    (fun w => by
      change (T (residualMap o x (Complex.I • RKHS.kerFun H w 1))) y = 0
      rw [map_smul, hr]
      exact himag w)
  have hf := congrArg (fun A : H →L[ℝ] ℂ => A f) hz
  change (T (residualMap o x f)) y = 0 at hf
  rw [residualMap_apply, map_sub, RKHS.coe_sub, Pi.sub_apply] at hf
  apply sub_eq_zero.mp at hf
  change (T f) y = (T (RKHS.kerFun H o (f x))) y
  simpa only [← (RKHS.kerFun H o).map_smul (f x) (1 : ℂ), smul_eq_mul, mul_one] using hf

/-- A full real isometry equivalence makes the calculated value map onto.
No inverse finite tests, label coverage, or origin-fixedness are required. -/
-- Review role: BRIDGE | EvaluationFiberFiniteContent.valueMap_surjective_of_finite_tests
theorem valueMap_surjective_of_finite_tests (o : X)
    (hzero : ∀ z, RKHS.kernel H z o 1 = 1)
    (U : H ≃ₗᵢ[ℝ] H) (x y : X)
    (hreal : ∀ w, (U (residual (H := H) o x w)) y = 0)
    (himag : ∀ w, (U (Complex.I • residual (H := H) o x w)) y = 0) :
    Function.Surjective (valueMap o (U : H →L[ℝ] H) y) := by
  intro c
  let f := U.symm (c • RKHS.kerFun H o 1)
  refine ⟨f x, ?_⟩
  rw [← evaluation_factorization_of_finite_tests o x y (U : H →L[ℝ] H) hreal himag f]
  change (U (U.symm (c • RKHS.kerFun H o 1))) y = c
  rw [U.apply_symm_apply, RKHS.coe_smul, Pi.smul_apply, RKHS.kerFun_apply, hzero]
  simp

/-- The SAME real transport carries the complete zero fiber in both
directions. Injectivity comes from the real two-dimensional value map,
not a finite-dimensional assumption on the RKHS. -/
-- Review role: MAIN | EvaluationFiberFiniteContent.zero_fiber_iff_of_finite_tests
theorem zero_fiber_iff_of_finite_tests (o : X)
    (hzero : ∀ z, RKHS.kernel H z o 1 = 1)
    (U : H ≃ₗᵢ[ℝ] H) (x y : X)
    (hreal : ∀ w, (U (residual (H := H) o x w)) y = 0)
    (himag : ∀ w, (U (Complex.I • residual (H := H) o x w)) y = 0) (f : H) :
    f x = 0 ↔ (U f) y = 0 := by
  have hi : Function.Injective (valueMap o (U : H →L[ℝ] H) y) :=
    Module.End.injective_of_surjective ℝ ℂ
      (f := (valueMap o (U : H →L[ℝ] H) y).toLinearMap)
      (valueMap_surjective_of_finite_tests o hzero U x y hreal himag)
  change f x = 0 ↔ ((U : H →L[ℝ] H) f) y = 0
  rw [evaluation_factorization_of_finite_tests o x y (U : H →L[ℝ] H) hreal himag f]
  exact ⟨fun h => by rw [h, map_zero], fun h => hi (by simpa using h)⟩

end Drk.FPL.EvaluationFiberFiniteContent
