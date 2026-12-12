import Drk.Papers.NoFreeParameters.C7Euler
import Mathlib.LinearAlgebra.Complex.Module

/-!
Transport on the same real Euler-generated scalar algebra has square one.
The ambient carrier is a real normed algebra, not an assumed complex manifold.
The established negative quadratic constructs the scalar algebra equivalence.
Any real-algebra endomorphism of that SAME generated algebra then has square
one, without continuity, connectedness, a chosen orientation, or an a priori
choice between linear and conjugating scalar transport.

The application excludes a symmetry whose square reverses a nonzero scalar
readout. Preservation of this scalar algebra and the readout transport law
remain explicit: an automorphism between different generated scalar slices,
or a map on a larger ambient algebra, is not such an endomorphism.
-/

noncomputable section
namespace Drk.FPL.GeneratedScalarTransportSquare

/-- Real-algebra transport of one complex scalar fiber has order at most two. -/
-- Review role: BRIDGE | GeneratedScalarTransportSquare.complex_transport_square
theorem complex_transport_square (σ : ℂ →ₐ[ℝ] ℂ) (z : ℂ) : σ (σ z) = z := by
  rcases Complex.real_algHom_eq_id_or_conj σ with h | h
  · rw [h]
    rfl
  · rw [h]
    exact star_star z

/-- The statement is intrinsic to the real scalar algebra, independent of
which real-algebra equivalence exhibits its complex structure. -/
-- Review role: MAIN | GeneratedScalarTransportSquare.transport_square
theorem transport_square {A : Type*} [Ring A] [Algebra ℝ A]
    (e : A ≃ₐ[ℝ] ℂ) (σ : A →ₐ[ℝ] A) (a : A) : σ (σ a) = a := by
  let τ : ℂ →ₐ[ℝ] ℂ := e.toAlgHom.comp (σ.comp e.symm.toAlgHom)
  have h := complex_transport_square τ (e a)
  apply e.injective
  simpa [τ] using h

/-- The existing negative quadratic supplies the scalar algebra: no complex
ambient coordinate space and no response-exhaustion premise is used here. -/
-- Review role: MAIN | GeneratedScalarTransportSquare.generated_transport_square
theorem generated_transport_square {A : Type*} [NormedRing A]
    [NormedAlgebra ℝ A] [Nontrivial A] (Q : A) {ω : ℝ} (hω : 0 < ω)
    (hquad : Q * Q = (-(ω ^ 2)) • (1 : A))
    (σ : Algebra.adjoin ℝ {Q} →ₐ[ℝ] Algebra.adjoin ℝ {Q})
    (a : Algebra.adjoin ℝ {Q}) : σ (σ a) = a :=
  transport_square (C7Euler.generatedComplexEquiv Q hω hquad) σ a

/-- A transported scalar readout is fixed by the square of the same symmetry.
This concludes only for a readout valued in the preserved scalar algebra. -/
-- Review role: MAIN | GeneratedScalarTransportSquare.readout_square
theorem readout_square {A X : Type*} [Ring A] [Algebra ℝ A]
    (e : A ≃ₐ[ℝ] ℂ) (D : X → A) (f : X → X) (σ : A →ₐ[ℝ] A)
    (htransport : ∀ x, D (f x) = σ (D x)) (x : X) :
    D (f (f x)) = D x := by
  rw [htransport, htransport, transport_square e]

/-- A nonzero readout cannot be both preserved by this squared scalar
transport and negated by the candidate's calculated squared action. -/
-- Review role: MAIN | GeneratedScalarTransportSquare.no_reversed_square
theorem no_reversed_square {A X : Type*} [Ring A] [Algebra ℝ A]
    (e : A ≃ₐ[ℝ] ℂ) (D : X → A) (f : X → X) (σ : A →ₐ[ℝ] A)
    (htransport : ∀ x, D (f x) = σ (D x)) (x : X)
    (hreverse : D (f (f x)) = -D x) (hne : D x ≠ 0) : False := by
  have h := (readout_square e D f σ htransport x).symm.trans hreverse
  have he : e (D x) = -e (D x) := by simpa using congrArg e h
  have hz : e (D x) = 0 := by
    have ht : (2 : ℂ) * e (D x) = 0 := by linear_combination he
    exact (mul_eq_zero.mp ht).resolve_left (by norm_num)
  exact hne (e.injective (by simpa using hz))

end Drk.FPL.GeneratedScalarTransportSquare
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
