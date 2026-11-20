import Drk.Papers.NoFreeParameters.KernelSectionTransport

/-!
Reciprocal reflection exchanges the canonical compact and noncompact scalar
chart kernels in every finite dimension. Either expression determines the
other, and the operation commutes with simultaneous linear coordinate changes.

Lean's complex inverse is totalized: the inverse of zero is zero. Consequently
the involution holds on all scalar chart functions, including their zeros.
The nonzero-denominator results below state where the canonical identity is
ordinary reciprocal cancellation; the pole-value result records the limitation
of the totalized formula. These are chart-kernel identities, not a linear
isomorphism of section or Hilbert spaces, nor a necessity theorem requiring
both signs in every reproductive datum.
-/

noncomputable section
namespace Drk.FPL.KernelCompactDuality

open KernelJetCarrier

variable {n : Type*}

/-- Scalar kernels on one complex coordinate carrier. -/
-- Review role: SUPPORT | KernelCompactDuality.ChartKernel
abbrev ChartKernel (n : Type*) := (n → ℂ) → (n → ℂ) → ℂ

/-- Reflect the second label and take the scalar reciprocal. -/
-- Review role: MAIN | KernelCompactDuality.dual
def dual (K : ChartKernel n) : ChartKernel n := fun z w => (K z (-w))⁻¹

-- Review role: SUPPORT | KernelCompactDuality.dual_apply
@[simp] theorem dual_apply (K : ChartKernel n) (z w : n → ℂ) :
    dual K z w = (K z (-w))⁻¹ := rfl

/-- Reflection and totalized inversion are both involutions. -/
-- Review role: MAIN | KernelCompactDuality.dual_dual
@[simp] theorem dual_dual (K : ChartKernel n) : dual (dual K) = K := by
  funext z w
  simp [dual]

-- Review role: SUPPORT | KernelCompactDuality.dual_involutive
theorem dual_involutive : Function.Involutive (dual (n := n)) := dual_dual

-- Review role: MAIN | KernelCompactDuality.dual_injective
theorem dual_injective : Function.Injective (dual (n := n)) :=
  dual_involutive.injective

/-- The reciprocal reflection is an equivalence of scalar chart functions. -/
-- Review role: MAIN | KernelCompactDuality.dualEquiv
def dualEquiv : ChartKernel n ≃ ChartKernel n where
  toFun := dual
  invFun := dual
  left_inv := dual_dual
  right_inv := dual_dual

-- Review role: SUPPORT | KernelCompactDuality.dualEquiv_apply
@[simp] theorem dualEquiv_apply (K : ChartKernel n) : dualEquiv K = dual K := rfl

/-- Either side of a dual pair determines the other. -/
-- Review role: MAIN | KernelCompactDuality.dual_eq_iff_eq_dual
theorem dual_eq_iff_eq_dual (K L : ChartKernel n) : dual K = L ↔ K = dual L := by
  constructor
  · intro h
    simpa using congrArg dual h
  · intro h
    simpa using congrArg dual h

-- Review role: SUPPORT | KernelCompactDuality.dual_ne_zero_iff
theorem dual_ne_zero_iff (K : ChartKernel n) (z w : n → ℂ) :
    dual K z w ≠ 0 ↔ K z (-w) ≠ 0 := by
  simp [dual]

/-- Ordinary reciprocal cancellation requires a nonzero reflected value. -/
-- Review role: MAIN | KernelCompactDuality.dual_mul_reflected
theorem dual_mul_reflected (K : ChartKernel n) (z w : n → ℂ)
    (h : K z (-w) ≠ 0) : dual K z w * K z (-w) = 1 :=
  inv_mul_cancel₀ h

section FiniteCoordinates

variable [Fintype n]

-- Review role: SUPPORT | KernelCompactDuality.overlap_neg_right
@[simp] theorem overlap_neg_right (z w : n → ℂ) : overlap z (-w) = -overlap z w := by
  simp [overlap, Finset.sum_neg_distrib]

/-- Reciprocal reflection exchanges the two canonical formulas exactly. -/
-- Review role: MAIN | KernelCompactDuality.dual_kernel
@[simp] theorem dual_kernel (compact : Bool) (p : ℕ) :
    dual (kernel (n := n) compact p) = kernel (!compact) p := by
  funext z w
  cases compact <;> simp [dual, kernel, sub_eq_add_neg]

/-- Any scalar kernel with the specified canonical dual is the opposite face. -/
-- Review role: MAIN | KernelCompactDuality.kernel_determined_by_dual
theorem kernel_determined_by_dual (K : ChartKernel n) (compact : Bool) (p : ℕ) :
    dual K = kernel compact p ↔ K = kernel (!compact) p := by
  rw [dual_eq_iff_eq_dual, dual_kernel]

/-- The opposite canonical expression is the unique reciprocal-reflection dual. -/
-- Review role: MAIN | KernelCompactDuality.exists_unique_kernel_dual
theorem exists_unique_kernel_dual (compact : Bool) (p : ℕ) :
    ∃! K : ChartKernel n, dual K = kernel compact p := by
  refine ⟨kernel (!compact) p, ?_, ?_⟩
  · simp
  · intro K h
    exact (kernel_determined_by_dual K compact p).mp h

/-- Away from its denominator zero, the noncompact chart expression is nonzero. -/
-- Review role: MAIN | KernelCompactDuality.noncompact_ne_zero
theorem noncompact_ne_zero (p : ℕ) (z w : n → ℂ)
    (h : 1 - overlap z w ≠ 0) : kernel false p z w ≠ 0 := by
  exact inv_ne_zero (pow_ne_zero p h)

/-- On the regular domain the reflected compact and noncompact values cancel. -/
-- Review role: MAIN | KernelCompactDuality.canonical_reciprocal_cancellation
theorem canonical_reciprocal_cancellation (p : ℕ) (z w : n → ℂ)
    (h : 1 - overlap z w ≠ 0) :
    kernel true p z (-w) * kernel false p z w = 1 := by
  simpa [kernel, sub_eq_add_neg] using mul_inv_cancel₀ (pow_ne_zero p h)

/-- At a pole the totalized chart formula is zero, not an analytic kernel value. -/
-- Review role: SUPPORT | KernelCompactDuality.noncompact_totalized_pole
theorem noncompact_totalized_pole (p : ℕ) (hp : p ≠ 0) (z w : n → ℂ)
    (h : 1 - overlap z w = 0) : kernel false p z w = 0 := by
  simp [kernel, h, hp]

/-- Simultaneous transport of both scalar-kernel coordinates by one matrix. -/
-- Review role: SUPPORT | KernelCompactDuality.coordinateTransport
def coordinateTransport (U : Matrix n n ℂ) (K : ChartKernel n) : ChartKernel n :=
  fun z w => K (U.mulVec z) (U.mulVec w)

/-- Every linear matrix coordinate map commutes with reciprocal reflection. -/
-- Review role: MAIN | KernelCompactDuality.dual_coordinateTransport
theorem dual_coordinateTransport (U : Matrix n n ℂ) (K : ChartKernel n) :
    dual (coordinateTransport U K) = coordinateTransport U (dual K) := by
  funext z w
  simp only [dual, coordinateTransport, Matrix.mulVec_neg]

/-- Exact invariance of one chart kernel propagates to its dual. -/
-- Review role: MAIN | KernelCompactDuality.dual_invariant
theorem dual_invariant (U : Matrix n n ℂ) (K : ChartKernel n)
    (h : ∀ z w, K (U.mulVec z) (U.mulVec w) = K z w) :
    ∀ z w, dual K (U.mulVec z) (U.mulVec w) = dual K z w := by
  intro z w
  simpa only [dual, Matrix.mulVec_neg] using congrArg Inv.inv (h z (-w))

/-- The two functions have exactly the same linear matrix invariances. -/
-- Review role: MAIN | KernelCompactDuality.dual_invariant_iff
theorem dual_invariant_iff (U : Matrix n n ℂ) (K : ChartKernel n) :
    (∀ z w, dual K (U.mulVec z) (U.mulVec w) = dual K z w) ↔
      (∀ z w, K (U.mulVec z) (U.mulVec w) = K z w) := by
  constructor
  · intro h
    simpa only [dual_dual] using dual_invariant U (dual K) h
  · exact dual_invariant U K

end FiniteCoordinates
end Drk.FPL.KernelCompactDuality
