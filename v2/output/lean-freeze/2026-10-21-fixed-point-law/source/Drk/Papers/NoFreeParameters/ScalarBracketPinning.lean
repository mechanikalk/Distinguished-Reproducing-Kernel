import Drk.Papers.NoFreeParameters.BracketCovectorTransport
import Drk.Papers.NoFreeParameters.BoundaryInvariantLine

/-!
Pin the selected real primitive contraction by an evaluated scalar bracket
identity. The full vector-valued bracket transports by B, while the SAME
scalarized bracket is unchanged under the horizontal transport A. This
supplies operator intertwining and fixes the contraction without assuming
either of those conclusions. If bracket values cover the vertical carrier,
it also fixes the scalar covector on that whole carrier.

The scalar bracket identity remains a construction obligation. Preservation
of the vector-valued bracket and metric alone does not supply it, nor does
pinning a scalar readout on a different complex carrier. The nonzero response
below comes from the selected candidate's bracket operator and its energy.
-/

noncomputable section
namespace Drk.FPL.ScalarBracketPinning

open Matrix PrimitiveGeneratorContraction BracketCovectorTransport

variable {n k G : Type*} [Fintype n] [DecidableEq n]
variable (beta : (n → ℝ) →ₗ[ℝ] (n → ℝ) →ₗ[ℝ] (k → ℝ))

omit [DecidableEq n] in
/-- Testing the same scalar readout on all bracket values pins its entire
covector when those values cover the candidate vertical space. -/
-- Review role: BRIDGE | ScalarBracketPinning.covector_fixed_of_scalar_bracket
theorem covector_fixed_of_scalar_bracket
    (A : Matrix n n ℝ) (B : (k → ℝ) →ₗ[ℝ] (k → ℝ))
    (ell : (k → ℝ) →ₗ[ℝ] ℝ)
    (hbeta : ∀ x y, beta (A.mulVec x) (A.mulVec y) = B (beta x y))
    (hscalar : ∀ x y, ell (beta (A.mulVec x) (A.mulVec y)) = ell (beta x y))
    (hcover : ∀ z, ∃ x y, beta x y = z) (z : k → ℝ) :
    ell (B z) = ell z := by
  obtain ⟨x, y, rfl⟩ := hcover z
  rw [← hbeta x y]
  exact hscalar x y

/-- Equality of the evaluated scalar bracket forms derives the operator
intertwining directly. Vertical coverage is unnecessary for this step. -/
-- Review role: MAIN | ScalarBracketPinning.bracketOperator_intertwines_of_scalar_bracket
theorem bracketOperator_intertwines_of_scalar_bracket
    (A : Matrix n n ℝ) (ell : (k → ℝ) →ₗ[ℝ] ℝ)
    (hA : A.transpose * A = 1)
    (hscalar : ∀ x y, ell (beta (A.mulVec x) (A.mulVec y)) = ell (beta x y)) :
    bracketOperator beta ell * A = A * bracketOperator beta ell := by
  have hf : LinearMap.BilinForm.comp (beta.compr₂ ell) A.toLin' A.toLin' =
      beta.compr₂ ell := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact hscalar x y
  have hm := congrArg LinearMap.BilinForm.toMatrix' hf
  have hM : A.transpose * scalarMatrix beta ell * A = scalarMatrix beta ell := by
    simpa only [LinearMap.BilinForm.toMatrix'_comp, LinearMap.toMatrix'_toLin'] using hm
  have hQt := congrArg Matrix.transpose hM
  have hQ : A.transpose * bracketOperator beta ell * A = bracketOperator beta ell := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc, bracketOperator] using hQt
  have hAA : A * A.transpose = 1 := mul_eq_one_comm.mp hA
  have he := congrArg (fun M : Matrix n n ℝ => A * M) hQ
  simpa only [← Matrix.mul_assoc, hAA, Matrix.one_mul] using he

/-- The same metric, vector bracket transport, and scalar bracket readout
fix the selected candidate contraction. No carrier-map intertwining is assumed. -/
-- Review role: MAIN | ScalarBracketPinning.contraction_fixed_of_scalar_bracket
theorem contraction_fixed_of_scalar_bracket
    (A : Matrix n n ℝ) (B : (k → ℝ) →ₗ[ℝ] (k → ℝ))
    (ell : (k → ℝ) →ₗ[ℝ] ℝ) (hA : A.transpose * A = 1)
    (hbeta : ∀ x y, beta (A.mulVec x) (A.mulVec y) = B (beta x y))
    (hscalar : ∀ x y, ell (beta (A.mulVec x) (A.mulVec y)) = ell (beta x y)) :
    B (contraction beta (bracketOperator beta ell)) =
      contraction beta (bracketOperator beta ell) := by
  exact (contraction_transport_of_intertwining beta A (bracketOperator beta ell)
    (bracketOperator beta ell) B hA
    (bracketOperator_intertwines_of_scalar_bracket beta A ell hA hscalar) hbeta).symm

/-- An isotropy representation with no invariant primitive line cannot
preserve a nonzero selected scalar bracket form under these SAME transports.
Its preservation must still be calculated from the candidate's evaluations. -/
-- Review role: MAIN | ScalarBracketPinning.no_nonzero_pinned_scalar_bracket
theorem no_nonzero_pinned_scalar_bracket
    (rho : G → (k → ℝ) ≃ₗ[ℝ] (k → ℝ))
    (hno : ¬ BoundaryInvariantLine.HasInvariantLine rho)
    (A : G → Matrix n n ℝ) (ell : (k → ℝ) →ₗ[ℝ] ℝ)
    (hA : ∀ g, (A g).transpose * A g = 1)
    (hbeta : ∀ g x y, beta ((A g).mulVec x) ((A g).mulVec y) = rho g (beta x y))
    (hscalar : ∀ g x y, ell (beta ((A g).mulVec x) ((A g).mulVec y)) = ell (beta x y))
    (hQ : bracketOperator beta ell ≠ 0) : False := by
  apply hno
  apply BoundaryInvariantLine.hasInvariantLine_iff.mpr
  refine ⟨contraction beta (bracketOperator beta ell),
    contraction_nonzero_of_bracketOperator beta ell hQ, ?_⟩
  intro g
  have hfix := contraction_fixed_of_scalar_bracket beta (A g) (rho g).toLinearMap
    ell (hA g) (hbeta g) (hscalar g)
  change rho g (contraction beta (bracketOperator beta ell)) =
    contraction beta (bracketOperator beta ell) at hfix
  rw [hfix]
  exact Submodule.mem_span_singleton_self _

end Drk.FPL.ScalarBracketPinning
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
