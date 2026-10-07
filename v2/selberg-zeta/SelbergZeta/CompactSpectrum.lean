import SelbergZeta.HilbertSchmidt
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
An orthonormal eigenbasis is constructed for a compact self-adjoint operator,
using mathlib's compact spectral theorem and Hilbert bases of its eigenspaces.
Its eigenvalue square sum computes the basis-independent Hilbert--Schmidt energy.
This does not construct the automorphic integral operator or its joint spectrum.
-/

noncomputable section

open Module Module.End LinearMap
open scoped InnerProductSpace ENNReal

namespace SelbergZeta

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

set_option backward.isDefEq.respectTransparency false in
/-- Compactness and self-adjointness yield an actual Hilbert eigenbasis. -/
theorem exists_compact_selfAdjoint_eigenbasis (T : E →L[ℂ] E)
    (hc : IsCompactOperator T) (hs : T.IsSymmetric) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ E) (eigenvalue : ι → ℝ),
      ∀ i, T (b i) = (eigenvalue i : ℂ) • b i := by
  classical
  have bases (z : ℂ) : ∃ (S : Set (eigenspace T.toLinearMap z))
      (B : HilbertBasis S ℂ (eigenspace T.toLinearMap z)), ⇑B = ((↑) : S → _) := by
    letI : CompleteSpace (eigenspace T.toLinearMap z) :=
      (ContinuousLinearMap.isClosed_eigenspace T z).completeSpace_coe
    exact exists_hilbertBasis ℂ (eigenspace T.toLinearMap z)
  choose S B hB using bases
  let v : (Σ z : ℂ, S z) → E := fun i ↦ (B i.1 i.2 : E)
  have hv : Orthonormal ℂ v :=
    hs.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
      (fun z ↦ (B z).orthonormal)
  have hspan : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro x hx
    have hxv (i : Σ z : ℂ, S z) : inner ℂ x (v i) = 0 :=
      inner_eq_zero_symm.mp (hx (v i) (Submodule.subset_span (Set.mem_range_self i)))
    have hxW (z : ℂ) : x ∈ (eigenspace T.toLinearMap z)ᗮ := by
      intro y hy
      have hsum := ((B z).hasSum_repr ⟨y, hy⟩).mapL
        ((innerSL ℂ x).comp (eigenspace T.toLinearMap z).subtypeL)
      have hzero : HasSum (fun _ : S z ↦ (0 : ℂ)) (inner ℂ x y) := by
        convert hsum using 1
        ext i
        simp only [ContinuousLinearMap.comp_apply, map_smul, innerSL_apply_apply,
          Submodule.subtypeL_apply]
        change 0 = (B z).repr ⟨y, hy⟩ i * inner ℂ x (v ⟨z, i⟩)
        rw [hxv, mul_zero]
      exact inner_eq_zero_symm.mp (hzero.unique hasSum_zero)
    have hxall : x ∈ (⨆ z : ℂ, eigenspace T.toLinearMap z)ᗮ := by
      rw [← Submodule.iInf_orthogonal]
      exact (Submodule.mem_iInf _).mpr hxW
    rwa [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs] at hxall
  let b := HilbertBasis.mkOfOrthogonalEqBot hv hspan
  have hb : ⇑b = v := HilbertBasis.coe_mkOfOrthogonalEqBot hv hspan
  refine ⟨Σ z : ℂ, S z, b, fun i ↦ i.1.re, ?_⟩
  intro i
  have heig : T (b i) = i.1 • b i := by
    rw [hb]
    exact mem_eigenspace_iff.mp (B i.1 i.2).property
  have hne : b i ≠ 0 := by
    intro h
    have := b.orthonormal.1 i
    simp [h] at this
  have hreal : (i.1.re : ℂ) = i.1 :=
    RCLike.conj_eq_iff_re.mp
      (hs.conj_eigenvalue_eq_self (hasEigenvalue_of_hasEigenvector
        ⟨mem_eigenspace_iff.mpr heig, hne⟩))
  rwa [hreal]

omit [CompleteSpace E] in
/-- In an orthonormal eigenbasis, the energy is the eigenvalue square sum. -/
theorem hilbertSchmidtEnergy_eigenbasis {ι : Type*} (b : HilbertBasis ι ℂ E)
    (T : E →L[ℂ] E) (eigenvalue : ι → ℝ)
    (he : ∀ i, T (b i) = (eigenvalue i : ℂ) • b i) :
    hilbertSchmidtEnergy b T = ∑' i, ENNReal.ofReal (eigenvalue i ^ 2) := by
  unfold hilbertSchmidtEnergy
  apply tsum_congr
  intro i
  rw [he, norm_smul, b.orthonormal.1 i, mul_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

/-- The spectral square sum agrees with the positive trace in every Hilbert basis. -/
theorem compact_spectral_square_trace {κ : Type*} (c : HilbertBasis κ ℂ E)
    (T : E →L[ℂ] E) (hc : IsCompactOperator T) (hs : T.IsSymmetric) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ E) (eigenvalue : ι → ℝ),
      (∀ i, T (b i) = (eigenvalue i : ℂ) • b i) ∧
      (∑' j, ENNReal.ofReal ((inner ℂ (c j) ((T.adjoint ∘L T) (c j))).re)) =
        ∑' i, ENNReal.ofReal (eigenvalue i ^ 2) := by
  obtain ⟨ι, b, eigenvalue, he⟩ := exists_compact_selfAdjoint_eigenbasis T hc hs
  refine ⟨ι, b, eigenvalue, he, ?_⟩
  rw [positive_diagonal_trace_eq_energy, hilbertSchmidtEnergy_basis_independent c b,
    hilbertSchmidtEnergy_eigenbasis b T eigenvalue he]

end SelbergZeta
