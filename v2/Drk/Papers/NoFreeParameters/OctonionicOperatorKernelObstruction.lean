-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Drk.Papers.NoFreeParameters.OctonionicEvaluationReproduction
import Drk.Papers.NoFreeParameters.OctonionicRelativePrimitive
import Mathlib.Analysis.InnerProductSpace.Reproducing

/-!
The literal ordered octonionic cubic endpoint, represented by real linear
left multiplication on the full eight-dimensional Euclidean value fiber.
Its operator kernel is not positive semidefinite on the strict open ball.

The connecting kernel identity is supplied by the canonical `RKHS.OfKernel`
construction itself. If this specified operator kernel were positive, its own
actual kernel sections would have the already calculated negative Gram. Thus
the main endpoint has no independently supplied evaluation maps, Gram formula,
sampling measure, flow, or primitive-line hypothesis.

This is a calculation for the displayed literal kernel and multiplication
order. It does not identify an arbitrary octonionic boundary construction with
that kernel, and it does not make the nonassociative value fiber a scalar field.
-/
noncomputable section
namespace Drk.FPL.OctonionicOperatorKernelObstruction
open OctonionicBoundaryObstruction OctonionicCubicEndpoint
open OctonionicCubicEndpointFiniteObstruction OctonionicEvaluationReproduction

-- Review role: SUPPORT | OctonionicOperatorKernelObstruction.coordinates
private def coordinates : Horizontal ≃ₗ[ℝ] Value where
  toFun := euclidean
  invFun v := (v 0, fun i => v i.succ)
  left_inv p := by
    apply Prod.ext
    · rfl
    · funext i
      fin_cases i <;> rfl
  right_inv v := by
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  map_add' p q := by
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  map_smul' r p := by
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl

/-- Octonionic left multiplication, represented as an actual real continuous
linear operator on the full Euclidean value fiber. -/
-- Review role: SUPPORT | OctonionicOperatorKernelObstruction.leftOperator
def leftOperator (q : Horizontal) : Value →L[ℝ] Value :=
  (coordinates.toLinearMap.comp
    ((q.1 • LinearMap.id + OctonionicRelativePrimitive.leftGenerator q.2).comp
      coordinates.symm.toLinearMap)).toContinuousLinearMap

/-- This operator has the specified full octonionic action, with its original
multiplication order; the unit is not an invariant value subspace. -/
-- Review role: BRIDGE | OctonionicOperatorKernelObstruction.leftOperator_apply
theorem leftOperator_apply (q v : Horizontal) :
    leftOperator q (euclidean v) = euclidean (octMul q v) := by
  change coordinates ((q.1 • LinearMap.id + OctonionicRelativePrimitive.leftGenerator q.2 :
      Horizontal →ₗ[ℝ] Horizontal)
    (coordinates.symm (coordinates v))) = coordinates (octMul q v)
  rw [coordinates.symm_apply_apply]
  congr 1
  apply Prod.ext
  · dsimp [OctonionicRelativePrimitive.leftGenerator, octMul]
    ring
  · funext i
    fin_cases i <;> dsimp [OctonionicRelativePrimitive.leftGenerator, octMul, cross] <;> ring

/-- The literal cubic endpoint as an operator-valued kernel on strictly
interior source labels. -/
-- Review role: SUPPORT | OctonionicOperatorKernelObstruction.operatorKernel
def operatorKernel : Matrix Ball Ball (Value →L[ℝ] Value) :=
  fun p q => leftOperator (OctonionicCubicEndpoint.kernel p.val q.val)

-- Review role: BRIDGE | OctonionicOperatorKernelObstruction.operatorKernel_apply
theorem operatorKernel_apply (p q : Ball) (v : Horizontal) :
    operatorKernel p q (euclidean v) =
      euclidean (octMul (OctonionicCubicEndpoint.kernel p.val q.val) v) :=
  leftOperator_apply _ _

/-- Canonical kernel sections would force the calculated seventeen-point
Gram to be nonnegative. Their exact Gram identity comes from `OfKernel`,
rather than an additional formula-identification hypothesis. -/
-- Review role: MAIN | OctonionicOperatorKernelObstruction.operatorKernel_not_posSemidef
theorem operatorKernel_not_posSemidef : ¬ operatorKernel.PosSemidef := by
  intro h
  letI : Fact operatorKernel.PosSemidef := ⟨h⟩
  let H := RKHS.OfKernel operatorKernel
  apply no_gram_realization (fun a =>
    RKHS.kerFun H (ballProbe a) (euclidean OctonionicCubicEndpoint.one))
  intro a b
  rw [RKHS.kerFun_inner, RKHS.kerFun_apply, RKHS.OfKernel.kernel_ofKernel,
    operatorKernel_apply, mul_one, unit_pairing]
  rfl

/-- No real RKHS with this full value fiber has the displayed literal kernel. -/
-- Review role: MAIN | OctonionicOperatorKernelObstruction.no_rkhs_kernel
theorem no_rkhs_kernel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H Ball Value] : RKHS.kernel H ≠ operatorKernel := by
  intro h
  apply operatorKernel_not_posSemidef
  rw [← h]
  exact RKHS.posSemidef_kernel H

end Drk.FPL.OctonionicOperatorKernelObstruction
