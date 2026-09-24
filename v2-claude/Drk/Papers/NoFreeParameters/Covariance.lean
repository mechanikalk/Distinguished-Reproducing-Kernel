import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Drk.Papers.DistinguishedReproducingKernel.KernelTransport

/-!
Well-posedness as presentation independence, and what it forces.

DRK §5 requires the closure value to be the same after every equivalent
presentation of the same event. At the level of the response this is
covariance: the return `T` commutes with every presentation equivalence.
If the equivalences act irreducibly on the response space, Schur's lemma
forces `T` to be a scalar; exact return then forces that scalar to be a
unit phase. So "well-posed and integrable", read with the equivalences
included, determines the return up to one phase. No two-term form, skew
generator, or C7 enters this step.

The scalars are also the whole commutant. In the paper's table the
commutant type (`ℝ`, `ℂ`, `ℍ`, of real dimension of skew part `0, 1, 3`) is
what distinguishes the real, complex and quaternionic rows; this file
proves the complex-type statement. Irreducibility of the candidate's
response space is a per-candidate input.
-/

noncomputable section
namespace Drk.FPL.Covariance

open Drk.DRK

section Schur

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Presentation independence: `T` commutes with every presentation equivalence. -/
def Covariant (S : Set (V →ₗ[ℂ] V)) (T : V →ₗ[ℂ] V) : Prop :=
  ∀ g ∈ S, g ∘ₗ T = T ∘ₗ g

/-- The equivalences leave no proper nonzero subspace invariant. -/
def Irreducible (S : Set (V →ₗ[ℂ] V)) : Prop :=
  ∀ W : Submodule ℂ V, (∀ g ∈ S, ∀ w ∈ W, g w ∈ W) → W = ⊥ ∨ W = ⊤

/-- Schur: a covariant return on an irreducible response space is scalar. -/
theorem schur_scalar [FiniteDimensional ℂ V] [Nontrivial V]
    {S : Set (V →ₗ[ℂ] V)} {T : V →ₗ[ℂ] V}
    (hirr : Irreducible S) (hcov : Covariant S T) :
    ∃ c : ℂ, T = c • LinearMap.id := by
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
  refine ⟨c, ?_⟩
  have hinv : ∀ g ∈ S, ∀ w ∈ Module.End.eigenspace T c, g w ∈ Module.End.eigenspace T c := by
    intro g hg w hw
    rw [Module.End.mem_eigenspace_iff] at hw ⊢
    have h := congrArg (fun f : V →ₗ[ℂ] V => f w) (hcov g hg)
    simp only [LinearMap.comp_apply] at h
    rw [← h, hw, map_smul]
  rcases hirr _ hinv with h | h
  · exact absurd h (Module.End.hasEigenvalue_iff.mp hc)
  · ext w
    have hw : w ∈ Module.End.eigenspace T c := h ▸ Submodule.mem_top
    rw [Module.End.mem_eigenspace_iff] at hw
    simpa using hw

/-- Scalars are covariant; with irreducibility they are the whole commutant. -/
theorem commutant_eq_scalars [FiniteDimensional ℂ V] [Nontrivial V]
    {S : Set (V →ₗ[ℂ] V)} (hirr : Irreducible S) :
    {T | Covariant S T} = Set.range (fun c : ℂ => c • (LinearMap.id : V →ₗ[ℂ] V)) := by
  ext T
  constructor
  · intro h
    obtain ⟨c, hc⟩ := schur_scalar hirr h
    exact ⟨c, hc.symm⟩
  · rintro ⟨c, rfl⟩ g _
    ext w
    simp

end Schur

section Kernel

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]

/-- Exact return of a scalar transport forces a unit phase. -/
theorem norm_eq_one_of_scalar_return [Nontrivial H] {T : H →L[ℂ] H} {c : ℂ}
    (hT : ∀ v, T v = c • v) (hK : KernelTransport.ReturnsKernel T) : ‖c‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have h := KernelTransport.norm_preserved T hK v
  rw [hT, norm_smul] at h
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hv) (h.trans (one_mul _).symm)

end Kernel
end Drk.FPL.Covariance
