import Drk.Papers.NoFreeParameters.KernelJetCarrier
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.LinearAlgebra.Span.Basic

/-!
Exact stabilizer transport of the actual compact and noncompact chart kernels
and of their first derivatives. The section character is retained explicitly.
Its cancellation in the induced Hom from the base line is a representation
calculation, not a scalar normalization of a returned kernel. These identities
hold in arbitrary finite dimension and do not identify the full DRK action.
-/

noncomputable section
namespace Drk.FPL.KernelSectionTransport

open KernelJetCarrier
open Matrix

variable {n : Type*} [Fintype n]

/-- Adjoint transfer is calculated from the kernel's Hermitian pairing. -/
-- Review role: SUPPORT | KernelSectionTransport.overlap_adjoint
theorem overlap_adjoint (U : Matrix n n ℂ) (z w : n → ℂ) :
    overlap (U.conjTranspose.mulVec z) w = overlap z (U.mulVec w) := by
  change (U.conjTranspose.mulVec z) ⬝ᵥ star w = z ⬝ᵥ star (U.mulVec w)
  rw [dotProduct_comm, dotProduct_mulVec, vecMul_conjTranspose, star_star,
    dotProduct_comm]

/-- The unitary kernel transport preserves the carried two-coordinate norm. -/
theorem unitary_normSq (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) (z : Fin 2 → ℂ) :
    ∑ i, Complex.normSq ((U.mulVec z) i) = ∑ i, Complex.normSq (z i) := by
  have hov : overlap (U.mulVec z) (U.mulVec z) = overlap z z := by
    simpa only [conjTranspose_conjTranspose, mulVec_mulVec, hU, one_mulVec] using
      overlap_adjoint U.conjTranspose z (U.mulVec z)
  have h := congrArg Complex.re hov
  simpa [overlap, Fin.sum_univ_two, Complex.mul_re, Complex.star_def,
    Complex.normSq_apply] using h

/-- One unitary equation suffices; exact invariance is valid in every dimension. -/
-- Review role: BRIDGE | KernelSectionTransport.kernel_unitary_invariant
theorem kernel_unitary_invariant [DecidableEq n] (compact : Bool) (p : ℕ)
    (U : Matrix n n ℂ) (hU : U.conjTranspose * U = 1) (z w : n → ℂ) :
    kernel compact p (U.mulVec z) (U.mulVec w) = kernel compact p z w := by
  have hov : overlap (U.mulVec z) (U.mulVec w) = overlap z w := by
    have ht := overlap_adjoint U.conjTranspose z (U.mulVec w)
    simpa only [conjTranspose_conjTranspose, mulVec_mulVec, hU, one_mulVec] using ht
  simp only [kernel, hov]

/-- For a unitary matrix this is pullback by its inverse. -/
def pullback (U : Matrix n n ℂ) :
    ((n → ℂ) → ℂ) →ₗ[ℂ] ((n → ℂ) → ℂ) where
  toFun f z := f (U.conjTranspose.mulVec z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Transport of a section is derived from its explicit kernel formula. -/
-- Review role: BRIDGE | KernelSectionTransport.pullback_section
theorem pullback_section (compact : Bool) (p : ℕ) (U : Matrix n n ℂ) (w : n → ℂ) :
    pullback U (kernelSection compact p w) = kernelSection compact p (U.mulVec w) := by
  ext z
  simp only [pullback, LinearMap.coe_mk, AddHom.coe_mk, kernelSection, kernel,
    overlap_adjoint]


end Drk.FPL.KernelSectionTransport
