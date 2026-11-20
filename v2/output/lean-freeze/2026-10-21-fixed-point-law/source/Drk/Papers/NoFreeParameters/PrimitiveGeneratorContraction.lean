import Drk.Papers.DistinguishedReproducingKernel.PrimitiveBoundaryLayer
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
A field-neutral contraction of a real horizontal generator with a bilinear
boundary bracket. The horizontal space uses finite real coordinates;
the coordinate basis is orthonormal for the Euclidean Gram pairing, without
installing an inner-product instance on the sup-normed function type.

The contraction sums beta(e_i,Q e_i). It belongs to the bracket-generated
primitive layer and is independent of the orthonormal basis. Its transport is
calculated from bracket transport and generator intertwining. A scalar trace
identity supplies a nonzero energy test when Q is the operator calculated
from an actual scalar pairing of the bracket. An arbitrary nonzero Q, or a
quadratic identity for Q, is not asserted to pass that test.

No generator, bracket identification, or full-input symmetry is supplied by
the unrestricted DRK datum here. These are finite real algebraic tools for
calculating those obligations in the same construction.
-/

noncomputable section
namespace Drk.FPL.PrimitiveGeneratorContraction

open Matrix
open Drk.DRK.PrimitiveBoundaryLayer
open scoped BigOperators

variable {n k : Type*} [Fintype n] [DecidableEq n]

/-- Contract the same generator against the full orthonormal coordinate basis. -/
-- Review role: SUPPORT | PrimitiveGeneratorContraction.contraction
def contraction (beta : (n → ℝ) →ₗ[ℝ] (n → ℝ) →ₗ[ℝ] (k → ℝ))
    (Q : Matrix n n ℝ) : k → ℝ :=
  ∑ i, beta (Pi.single i 1) (Q.mulVec (Pi.single i 1))

/-- Pair the actual bracket with a real linear functional, then take its matrix. -/
-- Review role: SUPPORT | PrimitiveGeneratorContraction.scalarMatrix
def scalarMatrix (beta : (n → ℝ) →ₗ[ℝ] (n → ℝ) →ₗ[ℝ] (k → ℝ))
    (ell : (k → ℝ) →ₗ[ℝ] ℝ) : Matrix n n ℝ :=
  LinearMap.BilinForm.toMatrix' (beta.compr₂ ell)

/-- The Euclidean operator characterized by g(Jx,y)=ell(beta(x,y)). -/
-- Review role: SUPPORT | PrimitiveGeneratorContraction.bracketOperator
def bracketOperator (beta : (n → ℝ) →ₗ[ℝ] (n → ℝ) →ₗ[ℝ] (k → ℝ))
    (ell : (k → ℝ) →ₗ[ℝ] ℝ) : Matrix n n ℝ :=
  (scalarMatrix beta ell).transpose

variable (beta : (n → ℝ) →ₗ[ℝ] (n → ℝ) →ₗ[ℝ] (k → ℝ))

/-- The transpose convention represents the Euclidean metric in the first slot. -/
-- Review role: BRIDGE | PrimitiveGeneratorContraction.bracketOperator_pairing
theorem bracketOperator_pairing (ell : (k → ℝ) →ₗ[ℝ] ℝ) (x y : n → ℝ) :
    (bracketOperator beta ell).mulVec x ⬝ᵥ y = ell (beta x y) := by
  rw [bracketOperator, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
    ← Matrix.toBilin'_apply', scalarMatrix, Matrix.toBilin'_toMatrix']
  rfl

/-- Every summand is an actual bracket, so the contraction is primitive. -/
-- Review role: BRIDGE | PrimitiveGeneratorContraction.contraction_mem_primitiveLayer
theorem contraction_mem_primitiveLayer (Q : Matrix n n ℝ) :
    contraction beta Q ∈ primitiveLayer beta := by
  apply Submodule.sum_mem
  intro i _
  exact Submodule.subset_span ⟨(Pi.single i 1, Q.mulVec (Pi.single i 1)), rfl⟩

/-- Exact scalar trace of the contraction, with the transpose convention fixed. -/
-- Review role: MAIN | PrimitiveGeneratorContraction.pairing_contraction_trace
theorem pairing_contraction_trace (ell : (k → ℝ) →ₗ[ℝ] ℝ) (Q : Matrix n n ℝ) :
    ell (contraction beta Q) = (scalarMatrix beta ell * Q).trace := by
  have hm := LinearMap.BilinForm.toMatrix'_compRight (beta.compr₂ ell) Q.toLin'
  rw [LinearMap.toMatrix'_toLin'] at hm
  rw [scalarMatrix, ← hm]
  simp [contraction, Matrix.trace, LinearMap.BilinForm.compRight_apply]

/-- Congruence of the two bracket slots calculates the changed contraction. -/
-- Review role: BRIDGE | PrimitiveGeneratorContraction.contraction_change_coordinates
theorem contraction_change_coordinates (A Q : Matrix n n ℝ) :
    contraction (beta.compl₁₂ A.toLin' A.toLin') Q =
      contraction beta (A * Q * A.transpose) := by
  ext a
  let ell : (k → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj a
  change ell (contraction (beta.compl₁₂ A.toLin' A.toLin') Q) =
    ell (contraction beta (A * Q * A.transpose))
  rw [pairing_contraction_trace, pairing_contraction_trace]
  have hf : (beta.compl₁₂ A.toLin' A.toLin').compr₂ ell =
      LinearMap.BilinForm.comp (beta.compr₂ ell) A.toLin' A.toLin' := rfl
  simp only [scalarMatrix, hf, LinearMap.BilinForm.toMatrix'_comp,
    LinearMap.toMatrix'_toLin']
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm A.transpose]
  simp only [Matrix.mul_assoc]

/-- Any orthonormal coordinate basis gives the same vector, with Q unchanged. -/
-- Review role: MAIN | PrimitiveGeneratorContraction.orthogonal_basis_independent
theorem orthogonal_basis_independent (A Q : Matrix n n ℝ)
    (hA : A.transpose * A = 1) :
    (∑ i, beta (A.mulVec (Pi.single i 1))
      (Q.mulVec (A.mulVec (Pi.single i 1)))) = contraction beta Q := by
  have hAA : A * A.transpose = 1 := mul_eq_one_comm.mp hA
  have hmul : A * (A.transpose * Q * A) = Q * A := by
    simp only [← Matrix.mul_assoc, hAA, Matrix.one_mul]
  calc
    _ = contraction (beta.compl₁₂ A.toLin' A.toLin') (A.transpose * Q * A) := by
      simp only [contraction, LinearMap.compl₁₂_apply, Matrix.toLin'_apply]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Matrix.mulVec_mulVec, hmul]
    _ = contraction beta (A * (A.transpose * Q * A) * A.transpose) :=
      contraction_change_coordinates beta A _
    _ = contraction beta Q := by rw [hmul, Matrix.mul_assoc, hAA, Matrix.mul_one]

/-- Full bracket transport gives transport of the contraction, not fixedness. -/
-- Review role: MAIN | PrimitiveGeneratorContraction.contraction_transport
theorem contraction_transport (A Q : Matrix n n ℝ) (B : (k → ℝ) →ₗ[ℝ] (k → ℝ))
    (hbeta : ∀ x y, beta (A.mulVec x) (A.mulVec y) = B (beta x y)) :
    contraction beta (A * Q * A.transpose) = B (contraction beta Q) := by
  rw [← contraction_change_coordinates]
  simp only [contraction, LinearMap.compl₁₂_apply, Matrix.toLin'_apply, map_sum, hbeta]

/-- Bracket transport may change the complete generating input and its bracket. -/
-- Review role: BRIDGE | PrimitiveGeneratorContraction.contraction_transport_between
theorem contraction_transport_between
    (beta' : (n → ℝ) →ₗ[ℝ] (n → ℝ) →ₗ[ℝ] (k → ℝ))
    (A Q : Matrix n n ℝ) (B : (k → ℝ) →ₗ[ℝ] (k → ℝ))
    (hbeta : ∀ x y, beta' (A.mulVec x) (A.mulVec y) = B (beta x y)) :
    contraction beta' (A * Q * A.transpose) = B (contraction beta Q) := by
  rw [← contraction_change_coordinates]
  simp only [contraction, LinearMap.compl₁₂_apply, Matrix.toLin'_apply, map_sum, hbeta]

/-- Orthogonal generator intertwining turns congruence into actual transport. -/
-- Review role: BRIDGE | PrimitiveGeneratorContraction.contraction_transport_of_intertwining
theorem contraction_transport_of_intertwining (A Q Q' : Matrix n n ℝ)
    (B : (k → ℝ) →ₗ[ℝ] (k → ℝ)) (hA : A.transpose * A = 1)
    (hQ : Q' * A = A * Q)
    (hbeta : ∀ x y, beta (A.mulVec x) (A.mulVec y) = B (beta x y)) :
    contraction beta Q' = B (contraction beta Q) := by
  have hAA : A * A.transpose = 1 := mul_eq_one_comm.mp hA
  have heq : Q' = A * Q * A.transpose := by
    calc
      Q' = Q' * (A * A.transpose) := by rw [hAA, Matrix.mul_one]
      _ = A * Q * A.transpose := by rw [← Matrix.mul_assoc, hQ]
  rw [heq]
  exact contraction_transport beta A Q B hbeta

/-- Fixed-input generator commutation gives fixedness in the primitive layer. -/
-- Review role: BRIDGE | PrimitiveGeneratorContraction.contraction_fixed
theorem contraction_fixed (A Q : Matrix n n ℝ) (B : (k → ℝ) →ₗ[ℝ] (k → ℝ))
    (hA : A.transpose * A = 1) (hQ : Q * A = A * Q)
    (hbeta : ∀ x y, beta (A.mulVec x) (A.mulVec y) = B (beta x y)) :
    B (contraction beta Q) = contraction beta Q :=
  (contraction_transport_of_intertwining beta A Q Q B hA hQ hbeta).symm

section FullInput

variable {State Boundary : Type*}

/-- Naturality transports the bracket and generator calculated at the full input. -/
-- Review role: MAIN | PrimitiveGeneratorContraction.contraction_transport_family
theorem contraction_transport_family
    (bracket : State → (n → ℝ) →ₗ[ℝ] (n → ℝ) →ₗ[ℝ] (k → ℝ))
    (generator : State → Matrix n n ℝ) (stateMap : State → State)
    (A : Matrix n n ℝ) (B : (k → ℝ) →ₗ[ℝ] (k → ℝ))
    (hA : A.transpose * A = 1)
    (hQ : ∀ s, generator (stateMap s) * A = A * generator s)
    (hbeta : ∀ s x y, bracket (stateMap s) (A.mulVec x) (A.mulVec y) =
      B (bracket s x y)) (s : State) :
    contraction (bracket (stateMap s)) (generator (stateMap s)) =
      B (contraction (bracket s) (generator s)) := by
  have hAA : A * A.transpose = 1 := mul_eq_one_comm.mp hA
  have heq : generator (stateMap s) = A * generator s * A.transpose := by
    calc
      _ = generator (stateMap s) * (A * A.transpose) := by rw [hAA, Matrix.mul_one]
      _ = A * generator s * A.transpose := by rw [← Matrix.mul_assoc, hQ]
  rw [heq]
  exact contraction_transport_between (bracket s) (bracket (stateMap s))
    A (generator s) B (hbeta s)

/-- Fixedness of the entire input yields a fixed primitive contraction. -/
-- Review role: BRIDGE | PrimitiveGeneratorContraction.contraction_fixed_of_full_input
theorem contraction_fixed_of_full_input
    (bracket : State → (n → ℝ) →ₗ[ℝ] (n → ℝ) →ₗ[ℝ] (k → ℝ))
    (generator : State → Matrix n n ℝ) (stateMap : State → State)
    (A : Matrix n n ℝ) (B : (k → ℝ) →ₗ[ℝ] (k → ℝ))
    (hA : A.transpose * A = 1)
    (hQ : ∀ s, generator (stateMap s) * A = A * generator s)
    (hbeta : ∀ s x y, bracket (stateMap s) (A.mulVec x) (A.mulVec y) =
      B (bracket s x y)) {s : State} (hfixed : stateMap s = s) :
    B (contraction (bracket s) (generator s)) =
      contraction (bracket s) (generator s) := by
  have h := contraction_transport_family bracket generator stateMap A B hA hQ hbeta s
  simpa only [hfixed] using h.symm

/-- Bare boundary fixedness is sufficient only after the contraction itself
has been proved independent of all other input data. The descent premise is
explicit and is not obtained from generator transport. -/
-- Review role: BRIDGE | PrimitiveGeneratorContraction.contraction_fixed_of_boundary_descent
theorem contraction_fixed_of_boundary_descent
    (bracket : State → (n → ℝ) →ₗ[ℝ] (n → ℝ) →ₗ[ℝ] (k → ℝ))
    (generator : State → Matrix n n ℝ) (stateMap : State → State)
    (A : Matrix n n ℝ) (B : (k → ℝ) →ₗ[ℝ] (k → ℝ))
    (hA : A.transpose * A = 1)
    (hQ : ∀ s, generator (stateMap s) * A = A * generator s)
    (hbeta : ∀ s x y, bracket (stateMap s) (A.mulVec x) (A.mulVec y) =
      B (bracket s x y))
    (boundary : State → Boundary)
    (hdescent : ∀ s t, boundary s = boundary t →
      contraction (bracket s) (generator s) = contraction (bracket t) (generator t))
    {s : State} (hfixed : boundary (stateMap s) = boundary s) :
    B (contraction (bracket s) (generator s)) =
      contraction (bracket s) (generator s) :=
  (contraction_transport_family bracket generator stateMap A B hA hQ hbeta s).symm.trans
    (hdescent (stateMap s) s hfixed)

end FullInput

/-- A nonzero calculated trace proves nonzero primitive response. -/
-- Review role: BRIDGE | PrimitiveGeneratorContraction.contraction_nonzero_of_trace
theorem contraction_nonzero_of_trace (ell : (k → ℝ) →ₗ[ℝ] ℝ) (Q : Matrix n n ℝ)
    (htrace : (scalarMatrix beta ell * Q).trace ≠ 0) : contraction beta Q ≠ 0 := by
  intro hzero
  apply htrace
  rw [← pairing_contraction_trace, hzero, map_zero]

/-- Using the bracket's own Euclidean operator gives an exact sum of squares. -/
-- Review role: MAIN | PrimitiveGeneratorContraction.pairing_contraction_energy
theorem pairing_contraction_energy (ell : (k → ℝ) →ₗ[ℝ] ℝ) :
    ell (contraction beta (bracketOperator beta ell)) =
      ∑ i, ∑ j, (scalarMatrix beta ell i j) ^ 2 := by
  rw [pairing_contraction_trace]
  simp [bracketOperator, Matrix.trace, Matrix.mul_apply, pow_two]

/-- Nonzero bracket operator supplies strictly positive energy, without a
quadratic-generator or response-rank assumption. -/
-- Review role: MAIN | PrimitiveGeneratorContraction.contraction_nonzero_of_bracketOperator
theorem contraction_nonzero_of_bracketOperator (ell : (k → ℝ) →ₗ[ℝ] ℝ)
    (hQ : bracketOperator beta ell ≠ 0) :
    contraction beta (bracketOperator beta ell) ≠ 0 := by
  have hC : scalarMatrix beta ell ≠ 0 := by
    intro h
    apply hQ
    simp [bracketOperator, h]
  have hentry : ∃ i j, scalarMatrix beta ell i j ≠ 0 := by
    by_contra! h
    apply hC
    ext i j
    exact h i j
  obtain ⟨i, j, hij⟩ := hentry
  have hrow : 0 < ∑ j, (scalarMatrix beta ell i j) ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hij)
      (Finset.single_le_sum (fun a _ => sq_nonneg (scalarMatrix beta ell i a))
        (Finset.mem_univ j))
  have henergy : 0 < ∑ i, ∑ j, (scalarMatrix beta ell i j) ^ 2 :=
    lt_of_lt_of_le hrow (Finset.single_le_sum
      (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg (scalarMatrix beta ell a b))
      (Finset.mem_univ i))
  intro hzero
  have h := pairing_contraction_energy beta ell
  rw [hzero, map_zero] at h
  linarith

/-- Exact return of a nonconstant kernel by the bracket's own operator forces
that operator, and hence its calculated primitive contraction, to be nonzero.
If the operator vanished, the same return equation would identify every kernel
value with its value at the origin. The kernel codomain is unrestricted; this
argument uses only the given real horizontal action and exact return. -/
-- Review role: MAIN | PrimitiveGeneratorContraction.contraction_nonzero_of_kernel_return
theorem contraction_nonzero_of_kernel_return {KernelValue : Type*}
    (ell : (k → ℝ) →ₗ[ℝ] ℝ) (K : (n → ℝ) → (n → ℝ) → KernelValue)
    (hK : ∃ x y, K x y ≠ K 0 0)
    (hreturn : ∀ x y,
      K ((bracketOperator beta ell).mulVec x)
        ((bracketOperator beta ell).mulVec y) = K x y) :
    contraction beta (bracketOperator beta ell) ≠ 0 := by
  apply contraction_nonzero_of_bracketOperator beta ell
  intro hzero
  obtain ⟨x, y, hxy⟩ := hK
  exact hxy (by simpa only [hzero, Matrix.zero_mulVec] using (hreturn x y).symm)

end Drk.FPL.PrimitiveGeneratorContraction
