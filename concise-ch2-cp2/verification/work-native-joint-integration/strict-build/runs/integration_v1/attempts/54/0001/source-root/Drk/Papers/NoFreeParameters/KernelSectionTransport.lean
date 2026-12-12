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

/-- The same computed pullback carries every first kernel derivative. -/
-- Review role: BRIDGE | KernelSectionTransport.pullback_jet
theorem pullback_jet (p : ℕ) (U : Matrix n n ℂ) (v : n → ℂ) :
    pullback U (jet p v) = jet p (U.mulVec v) := by
  ext z
  simp only [pullback, LinearMap.coe_mk, AddHom.coe_mk, jet, overlap_adjoint]

/-- The genuine section action includes its line character. -/
def weightedAction (χ : ℂ) (U : Matrix n n ℂ) :
    ((n → ℂ) → ℂ) →ₗ[ℂ] ((n → ℂ) → ℂ) := χ • pullback U

-- Review role: BRIDGE | KernelSectionTransport.weighted_section_transport
theorem weighted_section_transport (compact : Bool) (p : ℕ)
    (χ : ℂ) (U : Matrix n n ℂ) (w : n → ℂ) :
    weightedAction χ U (kernelSection compact p w) =
      χ • kernelSection compact p (U.mulVec w) := by
  simp only [weightedAction, LinearMap.smul_apply, pullback_section]

-- Review role: BRIDGE | KernelSectionTransport.weighted_jet_transport
theorem weighted_jet_transport (p : ℕ) (χ : ℂ) (U : Matrix n n ℂ) (v : n → ℂ) :
    weightedAction χ U (jet p v) = χ • jet p (U.mulVec v) := by
  simp only [weightedAction, LinearMap.smul_apply, pullback_jet]

/-- The source line for the relative Hom is the actual origin kernel-section
line. Its character is calculated by transporting that same section. -/
-- Review role: BRIDGE | KernelSectionTransport.weighted_origin_section
theorem weighted_origin_section (compact : Bool) (p : ℕ)
    (χ : ℂ) (U : Matrix n n ℂ) :
    weightedAction χ U (kernelSection compact p 0) =
      χ • kernelSection compact p 0 := by
  simpa using weighted_section_transport compact p χ U 0

/-- Postcomposition on sections and inverse precomposition on the origin
kernel-section line span{k₀}, whose character was computed above:
the induced action on Hom(line, first jets). No kernel is divided by a scalar. -/
def relativeHomAction (χ : ℂ) (U : Matrix n n ℂ)
    (F : ℂ →ₗ[ℂ] ((n → ℂ) → ℂ)) : ℂ →ₗ[ℂ] ((n → ℂ) → ℂ) :=
  (weightedAction χ U).comp (F.comp (χ⁻¹ • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)))

/-- The common origin-section-line character cancels only in the induced relative Hom
representation; raw weighted section transport above still contains χ. -/
-- Review role: BRIDGE | KernelSectionTransport.relative_jet_transport
theorem relative_jet_transport (p : ℕ) (χ : ℂ) (hχ : χ ≠ 0)
    (U : Matrix n n ℂ) (v : n → ℂ) :
    relativeHomAction χ U (LinearMap.toSpanSingleton ℂ _ (jet p v)) =
      LinearMap.toSpanSingleton ℂ _ (jet p (U.mulVec v)) := by
  apply LinearMap.ext
  intro c
  funext z
  simp only [relativeHomAction, weightedAction, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.id_apply, LinearMap.toSpanSingleton_apply,
    pullback, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
  rw [show jet p v (U.conjTranspose.mulVec z) = jet p (U.mulVec v) z by
    simp only [jet, overlap_adjoint]]
  field_simp

end Drk.FPL.KernelSectionTransport
