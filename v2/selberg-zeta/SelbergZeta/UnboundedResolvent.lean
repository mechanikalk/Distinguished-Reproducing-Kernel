import SelbergZeta.CompactSpectrum
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
An unbounded operator is constructed on the range of an injective bounded
resolvent. Symmetry of the resolvent implies self-adjointness, including equality
of adjoint domains, not just formal symmetry. Compactness then supplies a Hilbert
eigenbasis for the unbounded operator. No geometric resolvent is assumed to have
been constructed: applying this to the quotient Laplacian requires that further
analytic construction and identification.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped InnerProductSpace

namespace SelbergZeta

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The operator `R⁻¹ - a` with its actual domain, the range of `R`. -/
def resolventOperator (R : E →L[ℂ] E) (hR : Function.Injective R) (a : ℝ) :
    E →ₗ.[ℂ] E where
  domain := R.range
  toFun := (LinearEquiv.ofInjective R.toLinearMap hR).symm.toLinearMap -
    (a : ℂ) • R.range.subtype

omit [CompleteSpace E] in
theorem resolventOperator_apply (R : E →L[ℂ] E) (hR : Function.Injective R)
    (a : ℝ) (x : E) :
    resolventOperator R hR a ⟨R x, LinearMap.mem_range_self R.toLinearMap x⟩ =
      x - (a : ℂ) • R x := by
  change (LinearEquiv.ofInjective R.toLinearMap hR).symm
    (LinearEquiv.ofInjective R.toLinearMap hR x) - (a : ℂ) • R x = _
  rw [LinearEquiv.symm_apply_apply]

omit [CompleteSpace E] in
theorem resolventOperator_apply_of_eq (R : E →L[ℂ] E) (hR : Function.Injective R)
    (a : ℝ) (x y : E) (he : R y = x) :
    resolventOperator R hR a ⟨x, ⟨y, he⟩⟩ = y - (a : ℂ) • x := by
  calc
    _ = resolventOperator R hR a
        ⟨R y, LinearMap.mem_range_self R.toLinearMap y⟩ :=
      congrArg (resolventOperator R hR a) (Subtype.ext he.symm)
    _ = y - (a : ℂ) • R y := resolventOperator_apply R hR a y
    _ = _ := by rw [he]

omit [CompleteSpace E] in
theorem resolventOperator_right_inverse (R : E →L[ℂ] E) (hR : Function.Injective R)
    (a : ℝ) (x : (resolventOperator R hR a).domain) :
    R (resolventOperator R hR a x + (a : ℂ) • (x : E)) = x := by
  change R (((LinearEquiv.ofInjective R.toLinearMap hR).symm x -
    (a : ℂ) • (x : E)) + (a : ℂ) • (x : E)) = x
  rw [sub_add_cancel]
  exact LinearEquiv.ofInjective_symm_apply _ _

/-- Injectivity and symmetry of the bounded resolvent imply dense domain. -/
theorem resolventOperator_dense_domain (R : E →L[ℂ] E) (hR : Function.Injective R)
    (hs : R.IsSymmetric) (a : ℝ) :
    Dense ((resolventOperator R hR a).domain : Set E) := by
  change Dense (R.range : Set E)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, ContinuousLinearMap.orthogonal_range,
    hs.clm_adjoint_eq]
  exact LinearMap.ker_eq_bot.mpr hR

omit [CompleteSpace E] in
theorem resolventOperator_formalAdjoint (R : E →L[ℂ] E) (hR : Function.Injective R)
    (hs : R.IsSymmetric) (a : ℝ) :
    (resolventOperator R hR a).IsFormalAdjoint (resolventOperator R hR a) := by
  intro x y
  obtain ⟨v, hv⟩ := x.property
  obtain ⟨w, hw⟩ := y.property
  have hx : x = ⟨R v, LinearMap.mem_range_self R.toLinearMap v⟩ :=
    Subtype.ext hv.symm
  have hy : y = ⟨R w, LinearMap.mem_range_self R.toLinearMap w⟩ :=
    Subtype.ext hw.symm
  subst x y
  simp only [resolventOperator_apply, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  rw [show inner ℂ (R v) w = inner ℂ v (R w) from hs v w]

/-- Equality of adjoint domains is proved by testing against every vector `R x`. -/
theorem resolventOperator_selfAdjoint (R : E →L[ℂ] E) (hR : Function.Injective R)
    (hs : R.IsSymmetric) (a : ℝ) : IsSelfAdjoint (resolventOperator R hR a) := by
  let A := resolventOperator R hR a
  have hd := resolventOperator_dense_domain R hR hs a
  have hf := resolventOperator_formalAdjoint R hR hs a
  have hle : A ≤ A.adjoint := hf.le_adjoint hd
  apply LinearPMap.isSelfAdjoint_def.mpr
  apply (LinearPMap.eq_of_le_of_domain_eq hle ?_).symm
  apply le_antisymm hle.1
  intro y hy
  let w := A.adjoint ⟨y, hy⟩
  have hw (x : E) : inner ℂ w (R x) = inner ℂ y (x - (a : ℂ) • R x) := by
    simpa only [A, resolventOperator_apply] using
      LinearPMap.adjoint_isFormalAdjoint hd ⟨y, hy⟩
        ⟨R x, LinearMap.mem_range_self R.toLinearMap x⟩
  have he : R (w + (a : ℂ) • y) = y := by
    apply ext_inner_right ℂ
    intro x
    rw [show inner ℂ (R (w + (a : ℂ) • y)) x =
      inner ℂ (w + (a : ℂ) • y) (R x) from hs _ _,
      inner_add_left, inner_smul_left, Complex.conj_ofReal, hw,
      inner_sub_right, inner_smul_right]
    ring
  exact ⟨w + (a : ℂ) • y, he⟩

theorem resolventOperator_closed (R : E →L[ℂ] E) (hR : Function.Injective R)
    (hs : R.IsSymmetric) (a : ℝ) : (resolventOperator R hR a).IsClosed :=
  (resolventOperator_selfAdjoint R hR hs a).isClosed

/-- The unbounded operator has a complete orthonormal basis of domain vectors,
with eigenvalues obtained by inverting the nonzero resolvent eigenvalues. -/
theorem resolventOperator_eigenbasis (R : E →L[ℂ] E) (hR : Function.Injective R)
    (hs : R.IsSymmetric) (hc : IsCompactOperator R) (a : ℝ) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ E) (μ : ι → ℝ),
      (∀ i, μ i ≠ 0) ∧
      (∀ i, R (b i) = (μ i : ℂ) • b i) ∧
      ∀ i, ∃ hi : b i ∈ (resolventOperator R hR a).domain,
        resolventOperator R hR a ⟨b i, hi⟩ = ((μ i)⁻¹ - a : ℝ) • b i := by
  obtain ⟨ι, b, μ, he⟩ := exists_compact_selfAdjoint_eigenbasis R hc hs
  have hn (i : ι) : μ i ≠ 0 := by
    intro hz
    have hzR : R (b i) = R 0 := by simp [he i, hz]
    have hzB := hR hzR
    have hb := b.orthonormal.1 i
    simp [hzB] at hb
  refine ⟨ι, b, μ, hn, he, ?_⟩
  intro i
  have hnC : (μ i : ℂ) ≠ 0 := by exact_mod_cast hn i
  have hr : R ((μ i : ℂ)⁻¹ • b i) = b i := by
    rw [map_smul, he, smul_smul, inv_mul_cancel₀ hnC, one_smul]
  refine ⟨⟨(μ i : ℂ)⁻¹ • b i, hr⟩, ?_⟩
  rw [resolventOperator_apply_of_eq R hR a (b i) _ hr, ← sub_smul]
  norm_cast

end SelbergZeta
