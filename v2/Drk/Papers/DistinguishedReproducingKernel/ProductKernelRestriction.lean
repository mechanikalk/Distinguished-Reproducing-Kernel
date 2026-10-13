import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

/-!
An exact kernel-return defect persists in a product when the same return
preserves the tested factor slice and the spectator kernel is nonzero there.
No reproduction, determinant, or trace law is inferred for a factor merely
from its being a factor. In particular, these lemmas do not assert that an
arbitrary composite reproductive action preserves every slice.
-/

namespace Drk.DRK.ProductKernelRestriction

variable {X Y 𝕜 : Type*} [Field 𝕜]

/-- The ordinary product kernel, with its original normalizations retained. -/
-- Review role: SUPPORT | ProductKernelRestriction.productKernel
def productKernel (K : X → X → 𝕜) (L : Y → Y → 𝕜)
    (x y : X × Y) : 𝕜 := K x.1 y.1 * L x.2 y.2

/-- The kernel on a fixed factor slice includes the spectator diagonal value. -/
-- Review role: BRIDGE | ProductKernelRestriction.kernel_on_slice
theorem kernel_on_slice (K : X → X → 𝕜) (L : Y → Y → 𝕜)
    (b : Y) (x y : X) :
    productKernel K L (x, b) (y, b) = K x y * L b b := rfl

/-- Any action preserving this slice inherits the factor's exact defect,
multiplied by a single fixed spectator value. No factorization away from the
slice is required. -/
-- Review role: BRIDGE | ProductKernelRestriction.defect_on_preserved_slice
theorem defect_on_preserved_slice (K : X → X → 𝕜) (L : Y → Y → 𝕜)
    (R : X × Y → X × Y) (f : X → X) (b : Y)
    (hslice : ∀ x, R (x, b) = (f x, b)) (x y : X) :
    productKernel K L (R (x, b)) (R (y, b)) - productKernel K L (x, b) (y, b) =
      (K (f x) (f y) - K x y) * L b b := by
  rw [hslice x, hslice y]
  simp only [productKernel]
  ring

/-- Exact product return forces exact factor return on a preserved slice. -/
-- Review role: MAIN | ProductKernelRestriction.return_restricts_to_factor
theorem return_restricts_to_factor (K : X → X → 𝕜) (L : Y → Y → 𝕜)
    (R : X × Y → X × Y) (f : X → X) (b : Y)
    (hb : L b b ≠ 0) (hslice : ∀ x, R (x, b) = (f x, b))
    (hreturn : ∀ x y, productKernel K L (R x) (R y) = productKernel K L x y) :
    ∀ x y, K (f x) (f y) = K x y := by
  intro x y
  have h := hreturn (x, b) (y, b)
  rw [hslice x, hslice y] at h
  exact mul_right_cancel₀ hb h

/-- A single failed factor requirement excludes exact return on the product. -/
-- Review role: MAIN | ProductKernelRestriction.no_return_of_factor_failure
theorem no_return_of_factor_failure (K : X → X → 𝕜) (L : Y → Y → 𝕜)
    (R : X × Y → X × Y) (f : X → X) (b : Y)
    (hb : L b b ≠ 0) (hslice : ∀ x, R (x, b) = (f x, b))
    (hfail : ¬ ∀ x y, K (f x) (f y) = K x y) :
    ¬ ∀ x y, productKernel K L (R x) (R y) = productKernel K L x y := by
  intro hreturn
  exact hfail (return_restricts_to_factor K L R f b hb hslice hreturn)

/-- For a factorwise return, a fixed spectator supplies slice preservation. -/
-- Review role: MAIN | ProductKernelRestriction.no_factorwise_return
theorem no_factorwise_return (K : X → X → 𝕜) (L : Y → Y → 𝕜)
    (f : X → X) (g : Y → Y) (b : Y) (hb : L b b ≠ 0) (hfixed : g b = b)
    (hfail : ¬ ∀ x y, K (f x) (f y) = K x y) :
    ¬ ∀ x y, productKernel K L (Prod.map f g x) (Prod.map f g y) =
      productKernel K L x y := by
  apply no_return_of_factor_failure K L (Prod.map f g) f b hb ?_ hfail
  intro x
  simp [hfixed]

end Drk.DRK.ProductKernelRestriction
