import Drk.Papers.NoFreeParameters.PrimitiveGeneratorContraction

/-!
Calculate transport of the operator obtained by pairing a real boundary
bracket with a scalar covector. The bracket and real metric alone transport
the covector by pullback; they do not fix it. Once that pullback identity is
supplied, generator intertwining and primitive-contraction transport follow
by finite real algebra.

The fixed-covector specialization keeps its extra invariance equation
explicit. In particular, nonzero contraction energy does not supply that
equation or select an invariant line under full H/O isotropy.
-/

noncomputable section
namespace Drk.FPL.BracketCovectorTransport

open Matrix PrimitiveGeneratorContraction

variable {n k : Type*} [Fintype n] [DecidableEq n]
variable (beta : (n → ℝ) →ₗ[ℝ] (n → ℝ) →ₗ[ℝ] (k → ℝ))

/-- The same scalar bracket form transforms by congruence when its covector
is pulled back along the vertical action. -/
-- Review role: BRIDGE | BracketCovectorTransport.scalarMatrix_congruence
theorem scalarMatrix_congruence
    (A : Matrix n n ℝ) (B : (k → ℝ) →ₗ[ℝ] (k → ℝ))
    (ell ell' : (k → ℝ) →ₗ[ℝ] ℝ)
    (hbeta : ∀ x y, beta (A.mulVec x) (A.mulVec y) = B (beta x y))
    (hell : ∀ v, ell' (B v) = ell v) :
    A.transpose * scalarMatrix beta ell' * A = scalarMatrix beta ell := by
  have hf : LinearMap.BilinForm.comp (beta.compr₂ ell') A.toLin' A.toLin' =
      beta.compr₂ ell := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change ell' (beta (A.mulVec x) (A.mulVec y)) = ell (beta x y)
    rw [hbeta, hell]
  have hm := congrArg LinearMap.BilinForm.toMatrix' hf
  simpa only [LinearMap.BilinForm.toMatrix'_comp, LinearMap.toMatrix'_toLin'] using hm

/-- Orthogonal horizontal transport derives the actual bracket-operator
intertwining equation, rather than assuming it independently. -/
-- Review role: MAIN | BracketCovectorTransport.bracketOperator_intertwines
theorem bracketOperator_intertwines
    (A : Matrix n n ℝ) (B : (k → ℝ) →ₗ[ℝ] (k → ℝ))
    (ell ell' : (k → ℝ) →ₗ[ℝ] ℝ) (hA : A.transpose * A = 1)
    (hbeta : ∀ x y, beta (A.mulVec x) (A.mulVec y) = B (beta x y))
    (hell : ∀ v, ell' (B v) = ell v) :
    bracketOperator beta ell' * A = A * bracketOperator beta ell := by
  have hAA : A * A.transpose = 1 := mul_eq_one_comm.mp hA
  have hm := congrArg Matrix.transpose
    (scalarMatrix_congruence beta A B ell ell' hbeta hell)
  have hQ : A.transpose * bracketOperator beta ell' * A =
      bracketOperator beta ell := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc, bracketOperator] using hm
  have he := congrArg (fun M : Matrix n n ℝ => A * M) hQ
  simpa only [← Matrix.mul_assoc, hAA, Matrix.one_mul] using he

/-- The primitive contraction follows the vertical action while the scalar
covector follows its calculated pullback rule. -/
-- Review role: MAIN | BracketCovectorTransport.contraction_covariant
theorem contraction_covariant
    (A : Matrix n n ℝ) (B : (k → ℝ) →ₗ[ℝ] (k → ℝ))
    (ell ell' : (k → ℝ) →ₗ[ℝ] ℝ) (hA : A.transpose * A = 1)
    (hbeta : ∀ x y, beta (A.mulVec x) (A.mulVec y) = B (beta x y))
    (hell : ∀ v, ell' (B v) = ell v) :
    contraction beta (bracketOperator beta ell') =
      B (contraction beta (bracketOperator beta ell)) :=
  contraction_transport_of_intertwining beta A (bracketOperator beta ell)
    (bracketOperator beta ell') B hA
    (bracketOperator_intertwines beta A B ell ell' hA hbeta hell) hbeta

/-- Fixedness follows if the SAME scalar covector is invariant. Bracket
covariance and nonzero energy do not provide this extra equation. -/
-- Review role: BRIDGE | BracketCovectorTransport.contraction_fixed_of_covector_fixed
theorem contraction_fixed_of_covector_fixed
    (A : Matrix n n ℝ) (B : (k → ℝ) →ₗ[ℝ] (k → ℝ))
    (ell : (k → ℝ) →ₗ[ℝ] ℝ) (hA : A.transpose * A = 1)
    (hbeta : ∀ x y, beta (A.mulVec x) (A.mulVec y) = B (beta x y))
    (hell : ∀ v, ell (B v) = ell v) :
    B (contraction beta (bracketOperator beta ell)) =
      contraction beta (bracketOperator beta ell) :=
  (contraction_covariant beta A B ell ell hA hbeta hell).symm

end Drk.FPL.BracketCovectorTransport
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
