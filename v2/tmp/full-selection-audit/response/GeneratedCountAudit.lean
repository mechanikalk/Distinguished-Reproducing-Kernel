import Drk.Papers.NoFreeParameters.KernelGeometryBridge
import Mathlib.LinearAlgebra.Dimension.Free

noncomputable section
namespace Drk.FPL.ResponseCountAudit
open C7Euler

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local instance : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
local instance : IsScalarTower ℝ ℂ H where
  smul_assoc r c v := by
    change ((r : ℂ) * c) • v = (r : ℂ) • (c • v)
    exact mul_smul (r : ℂ) c v
local instance : IsScalarTower ℝ (H →L[ℂ] H) H where
  smul_assoc _ _ _ := rfl

theorem boundary_finrank_of_return {Q : H →L[ℂ] H} {u : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q u a b) (V : Submodule ℂ H)
    (hstable : ∀ v ∈ V, Q v ∈ V) :
    letI := returnComplexAction h
    Module.finrank ℂ (boundaryOfReturn h V hstable) = Module.finrank ℂ V := by
  have hold := Module.finrank_mul_finrank ℝ ℂ V
  have hext (r : ℝ) (v : H) :
      letI := returnComplexAction h; (r : ℂ) • v = r • v :=
    complexAction_extends_real Q (returnFrequency_pos h) (returnFrequency_square h) r v
  letI := returnComplexAction h
  letI : IsScalarTower ℝ ℂ H := IsScalarTower.of_algebraMap_smul hext
  let B := boundaryOfReturn h V hstable
  let e : B ≃ₗ[ℝ] V := {
    toFun := fun v => ⟨v.val, v.property⟩
    invFun := fun v => ⟨v.val, v.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hnew := Module.finrank_mul_finrank ℝ ℂ B
  have he := e.finrank_eq
  rw [Complex.finrank_real_complex] at hold hnew
  dsimp [B] at hnew he
  omega

#print axioms boundary_finrank_of_return
end Drk.FPL.ResponseCountAudit
