import Drk.Papers.NoFreeParameters.RealMarkerJet
import Drk.Papers.NoFreeParameters.PrimitiveGeneratorContraction
import Drk.Papers.NoFreeParameters.KernelGeometryCover
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
The native alternating real pairing cannot generate an exact primitive return.
Its bracket vanishes by symmetry of the real metric. The Euclidean bracket
operator, including every scalar normalization, consequently vanishes. At one
strictly interior half-coordinate probe the original signed cubic kernel is
not its origin value, so this generated return fails exact kernel reproduction
on either sign and in every positive finite coordinate dimension.

No independently nonzero primitive response is assumed: the general bracket
endpoint uses the existing kernel-return supplier for nonzero contraction.
The concrete probe then supplies nonconstancy from the actual real kernel.
This excludes the native bracket-generated return. It does not assert that
every real orthogonal action is a bracket operator or fails kernel return.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.RealPrimitiveReturn

open Matrix PrimitiveGeneratorContraction Drk.DRK.PrimitiveBoundaryLayer
open scoped InnerProductSpace

section RealHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem realDifference_zero (x y : E) :
    inner ℝ x y - inner ℝ y x = 0 := sub_eq_zero.mpr (real_inner_comm x y).symm

/-- The antisymmetrized metric pairing is the real counterpart of the
horizontal Levi-pairing calculation. -/
-- Review role: SUPPORT | RealPrimitiveReturn.nativeBracket
def nativeBracket (q : E) : E →ₗ[ℝ] E →ₗ[ℝ] E where
  toFun x :=
    { toFun := fun y => (inner ℝ x y - inner ℝ y x) • q
      map_add' y z := by simp only [realDifference_zero, zero_smul, add_zero]
      map_smul' a y := by simp only [realDifference_zero, zero_smul, smul_zero] }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change (inner ℝ (x + y) z - inner ℝ z (x + y)) • q =
      (inner ℝ x z - inner ℝ z x) • q + (inner ℝ y z - inner ℝ z y) • q
    simp only [realDifference_zero, zero_smul, add_zero]
  map_smul' a x := by
    apply LinearMap.ext
    intro y
    change (inner ℝ (a • x) y - inner ℝ y (a • x)) • q =
      a • ((inner ℝ x y - inner ℝ y x) • q)
    simp only [realDifference_zero, zero_smul, smul_zero]

/-- No imaginary pairing remains on a native real Hilbert carrier. -/
-- Review role: MAIN | RealPrimitiveReturn.nativeBracket_zero
theorem nativeBracket_zero (q : E) : nativeBracket q = 0 := by
  ext x y
  change (inner ℝ x y - inner ℝ y x) • q = 0
  rw [real_inner_comm x y, sub_self, zero_smul]

/-- The zero primitive layer is calculated from the real bracket itself. -/
-- Review role: MAIN | RealPrimitiveReturn.native_primitiveLayer_zero
theorem native_primitiveLayer_zero (q : E) : primitiveLayer (nativeBracket q) = ⊥ := by
  rw [nativeBracket_zero, primitiveLayer_zero]

end RealHilbert

section Coordinates

variable {m : ℕ}

private theorem dotDifference_zero (x y : Fin m → ℝ) :
    x ⬝ᵥ y - y ⬝ᵥ x = 0 := sub_eq_zero.mpr (dotProduct_comm x y)

/-- The same real bracket in the Euclidean coordinates used by the finite
contraction API. No sup-norm inner-product instance is installed. -/
-- Review role: SUPPORT | RealPrimitiveReturn.coordinateBracket
def coordinateBracket (q : Fin m → ℝ) :
    (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun x :=
    { toFun := fun y => (x ⬝ᵥ y - y ⬝ᵥ x) • q
      map_add' y z := by simp only [dotDifference_zero, zero_smul, add_zero]
      map_smul' a y := by simp only [dotDifference_zero, zero_smul, smul_zero] }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change ((x + y) ⬝ᵥ z - z ⬝ᵥ (x + y)) • q =
      (x ⬝ᵥ z - z ⬝ᵥ x) • q + (y ⬝ᵥ z - z ⬝ᵥ y) • q
    simp only [dotDifference_zero, zero_smul, add_zero]
  map_smul' a x := by
    apply LinearMap.ext
    intro y
    change ((a • x) ⬝ᵥ y - y ⬝ᵥ (a • x)) • q =
      a • ((x ⬝ᵥ y - y ⬝ᵥ x) • q)
    simp only [dotDifference_zero, zero_smul, smul_zero]

/-- The finite coordinate bracket is the same zero alternating real pairing. -/
-- Review role: BRIDGE | RealPrimitiveReturn.coordinateBracket_zero
theorem coordinateBracket_zero (q : Fin m → ℝ) : coordinateBracket q = 0 := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  change (x ⬝ᵥ y - y ⬝ᵥ x) • q = 0
  rw [dotProduct_comm x y, sub_self, zero_smul]

/-- The native primitive operator has no nonzero normalization to select. -/
-- Review role: MAIN | RealPrimitiveReturn.normalized_operator_zero
theorem normalized_operator_zero (q : Fin m → ℝ)
    (ell : (Fin m → ℝ) →ₗ[ℝ] ℝ) (a : ℝ) :
    a • bracketOperator (coordinateBracket q) ell = 0 := by
  rw [coordinateBracket_zero]
  have hz : scalarMatrix (0 : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) ell = 0 := by
    ext i j
    change ell 0 = 0
    exact ell.map_zero
  simp [bracketOperator, hz]

/-- The SAME real marker kernel in the contraction's Euclidean coordinates. -/
-- Review role: SUPPORT | RealPrimitiveReturn.coordinateKernel
def coordinateKernel (compact : Bool) (x y : Fin m → ℝ) : ℝ :=
  RealMarkerJet.kernel compact (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin m))
    (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin m))

/-- Coordinate evaluation retains the original signed cubic kernel. -/
-- Review role: BRIDGE | RealPrimitiveReturn.coordinateKernel_formula
theorem coordinateKernel_formula (compact : Bool) (x y : Fin m → ℝ) :
    coordinateKernel compact x y =
      if compact then (1 + x ⬝ᵥ y) ^ 3 else ((1 - x ⬝ᵥ y) ^ 3)⁻¹ := by
  have hi : inner ℝ (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin m))
      (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin m)) = x ⬝ᵥ y := by
    change (∑ i, y i * x i) = ∑ i, x i * y i
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [coordinateKernel, RealMarkerJet.kernel, hi]

/-- A common strictly interior source probe in every positive dimension. -/
-- Review role: SUPPORT | RealPrimitiveReturn.halfProbe
def halfProbe (j : Fin m) : Fin m → ℝ := Pi.single j (1 / 2)

/-- The probe has squared radius one quarter, independently of dimension. -/
-- Review role: BRIDGE | RealPrimitiveReturn.halfProbe_radius
theorem halfProbe_radius (j : Fin m) : halfProbe j ⬝ᵥ halfProbe j = 1 / 4 := by
  rw [halfProbe, dotProduct_single]
  simp
  norm_num

/-- Both signs are evaluated at the SAME strictly interior probe. -/
-- Review role: MAIN | RealPrimitiveReturn.kernel_probe_values
theorem kernel_probe_values (j : Fin m) :
    coordinateKernel true (halfProbe j) (halfProbe j) = 125 / 64 ∧
      coordinateKernel false (halfProbe j) (halfProbe j) = 64 / 27 := by
  constructor <;> rw [coordinateKernel_formula, halfProbe_radius] <;> norm_num

private theorem kernel_origin (compact : Bool) :
    coordinateKernel compact (0 : Fin m → ℝ) 0 = 1 := by
  rw [coordinateKernel_formula]
  cases compact <;> simp

/-- Nonconstancy is a calculated kernel value, not a response hypothesis. -/
-- Review role: MAIN | RealPrimitiveReturn.kernel_nonconstant
theorem kernel_nonconstant (compact : Bool) (hm : 0 < m) :
    ∃ x y : Fin m → ℝ,
      coordinateKernel compact x y ≠ coordinateKernel compact (0 : Fin m → ℝ) 0 := by
  let j : Fin m := ⟨0, hm⟩
  refine ⟨halfProbe j, halfProbe j, ?_⟩
  rw [kernel_origin]
  cases compact
  · rw [(kernel_probe_values j).2]; norm_num
  · rw [(kernel_probe_values j).1]; norm_num

/-- A zero bracket cannot reproduce a nonconstant kernel by its own operator.
The existing field-neutral supplier derives the impossible nonzero primitive
contraction directly from that exact return equation. -/
-- Review role: MAIN | RealPrimitiveReturn.no_return_of_zero_bracket
theorem no_return_of_zero_bracket {n k : Type*} [Fintype n] [DecidableEq n]
    {Value : Type*}
    (beta : (n → ℝ) →ₗ[ℝ] (n → ℝ) →ₗ[ℝ] (k → ℝ)) (hbeta : beta = 0)
    (ell : (k → ℝ) →ₗ[ℝ] ℝ) (K : (n → ℝ) → (n → ℝ) → Value)
    (hK : ∃ x y, K x y ≠ K 0 0) :
    ¬ ∀ x y, K ((bracketOperator beta ell).mulVec x)
      ((bracketOperator beta ell).mulVec y) = K x y := by
  intro hreturn
  have hne := contraction_nonzero_of_kernel_return beta ell K hK hreturn
  have hm := contraction_mem_primitiveLayer beta (bracketOperator beta ell)
  have hbot : primitiveLayer beta = ⊥ := by rw [hbeta, primitiveLayer_zero]
  rw [hbot] at hm
  exact hne ((Submodule.mem_bot ℝ).mp hm)

/-- A kernel that determines a nontrivial metric supplies its own nonconstant
comparison. Consequently the native real bracket cannot return that kernel,
regardless of its profile or value type. This concerns the displayed native
bracket action; it does not identify an arbitrary proposal's action with it. -/
-- Review role: MAIN | RealPrimitiveReturn.no_native_return_of_kernel_metric
theorem no_native_return_of_kernel_metric [Nontrivial (Fin m → ℝ)] {V : Type*}
    (K : (Fin m → ℝ) → (Fin m → ℝ) → V)
    (readout : V → V → V → V → ℝ)
    (hmetric : KernelGeometryCover.MetricFromKernel K readout)
    (q : Fin m → ℝ) (ell : (Fin m → ℝ) →ₗ[ℝ] ℝ) :
    ¬ ∀ x y, K ((bracketOperator (coordinateBracket q) ell).mulVec x)
      ((bracketOperator (coordinateBracket q) ell).mulVec y) = K x y :=
  no_return_of_zero_bracket (coordinateBracket q) (coordinateBracket_zero q) ell K
    (KernelGeometryCover.kernel_nonconstant_of_metric K readout hmetric)

/-- Exact return fails for the native real primitive operator, on both
compact and noncompact signed cubic kernels, in every positive dimension. -/
-- Review role: MAIN | RealPrimitiveReturn.no_native_kernel_return
theorem no_native_kernel_return (compact : Bool) (hm : 0 < m)
    (q : Fin m → ℝ) (ell : (Fin m → ℝ) →ₗ[ℝ] ℝ) :
    ¬ ∀ x y, coordinateKernel compact
      ((bracketOperator (coordinateBracket q) ell).mulVec x)
      ((bracketOperator (coordinateBracket q) ell).mulVec y) =
      coordinateKernel compact x y :=
  no_return_of_zero_bracket (coordinateBracket q) (coordinateBracket_zero q)
    ell (coordinateKernel compact) (kernel_nonconstant compact hm)

/-- No scalar normalization repairs the native zero operator. The failure
is already witnessed at a strictly interior half-coordinate source. -/
-- Review role: MAIN | RealPrimitiveReturn.normalized_return_probe_defect
theorem normalized_return_probe_defect (compact : Bool) (j : Fin m)
    (q : Fin m → ℝ) (ell : (Fin m → ℝ) →ₗ[ℝ] ℝ) (a : ℝ) :
    coordinateKernel compact
      ((a • bracketOperator (coordinateBracket q) ell).mulVec (halfProbe j))
      ((a • bracketOperator (coordinateBracket q) ell).mulVec (halfProbe j)) ≠
      coordinateKernel compact (halfProbe j) (halfProbe j) := by
  rw [normalized_operator_zero, Matrix.zero_mulVec, kernel_origin]
  cases compact
  · rw [(kernel_probe_values j).2]; norm_num
  · rw [(kernel_probe_values j).1]; norm_num

end Coordinates
end Drk.FPL.RealPrimitiveReturn
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
