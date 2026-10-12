import Drk.Papers.NoFreeParameters.QuaternionicBoundaryObstruction
import Drk.Papers.NoFreeParameters.OctonionicBoundaryObstruction
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
Scalar first variations under the calculated noncomplex boundary symmetries.

This file uses ordinary finite coordinate spaces and their continuous linear
maps; no inner-product instance is assigned to the sup-normed function space.
The finite Euclidean pairing is used algebraically to identify a functional's
coefficient vector. Exact invariance of a scalar functional under the actual
quaternionic or octonionic boundary symmetries forces that functional to vanish.

For a differentiable scalar function, invariance of its derivative at the
symmetry-fixed zero follows by the chain rule from naturality of the function.
No invariant line or nonzero response is supplied. These theorems do not assert
that an actual DRK primitive response is such a scalar first variation; that
identification, and the scalar function's calculated naturality, remain the
construction obligations. The conclusion is vanishing, not a nonzero line.
-/

noncomputable section
namespace Drk.FPL.BoundaryScalarObstruction

open scoped BigOperators

/-- The Euclidean coordinate pairing, independent of the function-space norm. -/
-- Review role: SUPPORT | BoundaryScalarObstruction.pairing
def pairing {n : ℕ} (u v : Fin n → ℝ) : ℝ := ∑ i, u i * v i

/-- The coefficients of a real linear scalar functional in the fixed coordinates. -/
-- Review role: SUPPORT | BoundaryScalarObstruction.coefficients
def coefficients {n : ℕ} (r : (Fin n → ℝ) →ₗ[ℝ] ℝ) : Fin n → ℝ :=
  fun i => r (Pi.single i 1)

-- Review role: SUPPORT | BoundaryScalarObstruction.coefficients_represents
theorem coefficients_represents {n : ℕ} (r : (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (v : Fin n → ℝ) : pairing (coefficients r) v = r v := by
  have hv : (∑ i : Fin n, v i • (Pi.single i (1 : ℝ) : Fin n → ℝ)) = v := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [← hv]
  simp only [map_sum, map_smul, smul_eq_mul, pairing, coefficients]
  apply Finset.sum_congr rfl
  intro i _
  ring

-- Review role: SUPPORT | BoundaryScalarObstruction.pairing_ext
theorem pairing_ext {n : ℕ} {u v : Fin n → ℝ}
    (h : ∀ w, pairing u w = pairing v w) : u = v := by
  funext i
  simpa [pairing, Pi.single_apply] using h (Pi.single i 1)

/-- Scalar invariance determines a fixed coefficient vector by a finite calculation. -/
-- Review role: BRIDGE | BoundaryScalarObstruction.coefficients_fixed
theorem coefficients_fixed {n : ℕ} (rho : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (hpair : ∀ u v, pairing (rho u) (rho v) = pairing u v)
    (r : (Fin n → ℝ) →ₗ[ℝ] ℝ) (hinv : ∀ v, r (rho v) = r v) :
    rho (coefficients r) = coefficients r := by
  apply pairing_ext
  intro w
  obtain ⟨v, rfl⟩ := rho.surjective w
  rw [hpair, coefficients_represents, coefficients_represents, hinv]

/-- Finite coordinate scalar obstruction; the nonzero line would be derived,
not an input rank premise. -/
-- Review role: BRIDGE | BoundaryScalarObstruction.linear_scalar_zero
theorem linear_scalar_zero {n : ℕ} {G : Type*}
    (rho : G → (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (hpair : ∀ g u v, pairing (rho g u) (rho g v) = pairing u v)
    (hno : ¬ BoundaryInvariantLine.HasInvariantLine rho)
    (r : (Fin n → ℝ) →ₗ[ℝ] ℝ) (hinv : ∀ g v, r (rho g v) = r v) : r = 0 := by
  by_contra hr
  have hc : coefficients r ≠ 0 := by
    intro h
    apply hr
    apply DFunLike.ext
    intro v
    have hv := coefficients_represents r v
    simpa [h, pairing] using hv.symm
  apply hno
  rw [BoundaryInvariantLine.hasInvariantLine_iff]
  refine ⟨coefficients r, hc, fun g => ?_⟩
  rw [coefficients_fixed (rho g) (hpair g) r (hinv g)]
  exact Submodule.mem_span_singleton_self _

/-- Polarization of the already proved quaternionic norm identity supplies
the same vertical Gram pairing. -/
-- Review role: BRIDGE | BoundaryScalarObstruction.quaternionic_preserves_pairing
theorem quaternionic_preserves_pairing
    (q : {q : Quaternion ℝ // Quaternion.normSq q = 1})
    (u v : QuaternionicBoundaryObstruction.Vertical) :
    pairing (QuaternionicBoundaryObstruction.unitQuaternionRotations q u)
      (QuaternionicBoundaryObstruction.unitQuaternionRotations q v) = pairing u v := by
  let rho := QuaternionicBoundaryObstruction.verticalAction q.val q.property
  have hu := QuaternionicBoundaryObstruction.verticalAction_preserves_normSq q.val q.property u
  have hv := QuaternionicBoundaryObstruction.verticalAction_preserves_normSq q.val q.property v
  have hs := QuaternionicBoundaryObstruction.verticalAction_preserves_normSq q.val q.property (u + v)
  change Quaternion.normSq (QuaternionicBoundaryObstruction.pure (rho u)) = _ at hu
  change Quaternion.normSq (QuaternionicBoundaryObstruction.pure (rho v)) = _ at hv
  change Quaternion.normSq (QuaternionicBoundaryObstruction.pure (rho (u + v))) = _ at hs
  rw [map_add] at hs
  change pairing (rho u) (rho v) = pairing u v
  simp [QuaternionicBoundaryObstruction.pure, Quaternion.normSq_def'] at hu hv hs
  simp [pairing, Fin.sum_univ_succ]
  nlinarith only [hu, hv, hs]

/-- Every invariant real scalar functional on the quaternionic vertical space vanishes.
This is the second layer when a horizontal coordinate exists; the zero-horizontal
case retains the separately calculated zero bracket layer. -/
-- Review role: MAIN | BoundaryScalarObstruction.quaternionic_scalar_zero
theorem quaternionic_scalar_zero
    (r : QuaternionicBoundaryObstruction.Vertical →L[ℝ] ℝ)
    (hinv : ∀ q v, r (QuaternionicBoundaryObstruction.unitQuaternionRotations q v) = r v) :
    r = 0 := by
  have h := linear_scalar_zero QuaternionicBoundaryObstruction.unitQuaternionRotations
    quaternionic_preserves_pairing QuaternionicBoundaryObstruction.no_invariant_vertical_line
    r.toLinearMap hinv
  apply DFunLike.ext
  intro v
  exact congrArg (fun T : QuaternionicBoundaryObstruction.Vertical →ₗ[ℝ] ℝ => T v) h

/-- Every invariant real scalar functional on the octonionic second layer vanishes. -/
-- Review role: MAIN | BoundaryScalarObstruction.octonionic_scalar_zero
theorem octonionic_scalar_zero
    (r : OctonionicBoundaryObstruction.Vertical →L[ℝ] ℝ)
    (hinv : ∀ b v, r (OctonionicBoundaryObstruction.verticalSymmetry b v) = r v) :
    r = 0 := by
  have h := linear_scalar_zero OctonionicBoundaryObstruction.verticalSymmetry
    OctonionicBoundaryObstruction.vertical_preserves_gram
    OctonionicBoundaryObstruction.no_invariant_line r.toLinearMap hinv
  apply DFunLike.ext
  intro v
  exact congrArg (fun T : OctonionicBoundaryObstruction.Vertical →ₗ[ℝ] ℝ => T v) h

/-- The chain rule derives derivative invariance at zero from scalar naturality.
The derivative is proved to exist; this does not use the totalized `fderiv` default. -/
-- Review role: BRIDGE | BoundaryScalarObstruction.derivative_invariant_at_zero
theorem derivative_invariant_at_zero {n : ℕ}
    (rho : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    {f : (Fin n → ℝ) → ℝ} {r : (Fin n → ℝ) →L[ℝ] ℝ}
    (hf : HasFDerivAt f r 0) (hnatural : ∀ v, f (rho v) = f v) (v : Fin n → ℝ) :
    r (rho v) = r v := by
  let e := rho.toContinuousLinearEquiv
  have he : HasFDerivAt e e.toContinuousLinearMap 0 := e.toContinuousLinearMap.hasFDerivAt
  have hf' : HasFDerivAt f r (e 0) := by simpa using hf
  have hc := hf'.comp 0 he
  have hfun : f ∘ e = f := funext hnatural
  rw [hfun] at hc
  have h := hc.unique hf
  exact congrArg (fun T : (Fin n → ℝ) →L[ℝ] ℝ => T v) h

/-- A natural quaternionic scalar first variation at the fixed origin is zero. -/
-- Review role: MAIN | BoundaryScalarObstruction.quaternionic_derivative_zero
theorem quaternionic_derivative_zero
    {f : QuaternionicBoundaryObstruction.Vertical → ℝ}
    {r : QuaternionicBoundaryObstruction.Vertical →L[ℝ] ℝ}
    (hf : HasFDerivAt f r 0)
    (hnatural : ∀ q v, f (QuaternionicBoundaryObstruction.unitQuaternionRotations q v) = f v) :
    r = 0 :=
  quaternionic_scalar_zero r (fun q v =>
    derivative_invariant_at_zero _ hf (hnatural q) v)

/-- A natural octonionic scalar first variation at the fixed origin is zero. -/
-- Review role: MAIN | BoundaryScalarObstruction.octonionic_derivative_zero
theorem octonionic_derivative_zero
    {f : OctonionicBoundaryObstruction.Vertical → ℝ}
    {r : OctonionicBoundaryObstruction.Vertical →L[ℝ] ℝ}
    (hf : HasFDerivAt f r 0)
    (hnatural : ∀ b v, f (OctonionicBoundaryObstruction.verticalSymmetry b v) = f v) :
    r = 0 :=
  octonionic_scalar_zero r (fun b v =>
    derivative_invariant_at_zero _ hf (hnatural b) v)

/-- Existence and vanishing of the derivative from ordinary differentiability. -/
-- Review role: BRIDGE | BoundaryScalarObstruction.quaternionic_hasFDerivAt_zero
theorem quaternionic_hasFDerivAt_zero
    {f : QuaternionicBoundaryObstruction.Vertical → ℝ}
    (hf : DifferentiableAt ℝ f 0)
    (hnatural : ∀ q v, f (QuaternionicBoundaryObstruction.unitQuaternionRotations q v) = f v) :
    HasFDerivAt f (0 : QuaternionicBoundaryObstruction.Vertical →L[ℝ] ℝ) 0 := by
  have h := quaternionic_derivative_zero hf.hasFDerivAt hnatural
  simpa only [h] using hf.hasFDerivAt

/-- Existence and vanishing of the derivative for the octonionic boundary. -/
-- Review role: BRIDGE | BoundaryScalarObstruction.octonionic_hasFDerivAt_zero
theorem octonionic_hasFDerivAt_zero
    {f : OctonionicBoundaryObstruction.Vertical → ℝ}
    (hf : DifferentiableAt ℝ f 0)
    (hnatural : ∀ b v, f (OctonionicBoundaryObstruction.verticalSymmetry b v) = f v) :
    HasFDerivAt f (0 : OctonionicBoundaryObstruction.Vertical →L[ℝ] ℝ) 0 := by
  have h := octonionic_derivative_zero hf.hasFDerivAt hnatural
  simpa only [h] using hf.hasFDerivAt

end Drk.FPL.BoundaryScalarObstruction
