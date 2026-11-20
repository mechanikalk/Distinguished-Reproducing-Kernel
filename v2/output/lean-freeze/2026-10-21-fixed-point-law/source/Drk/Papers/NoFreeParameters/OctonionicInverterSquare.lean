import Drk.Papers.NoFreeParameters.CompactKernelTransportNormalization

/-!
The explicit octonionic inverter has a square root among genuine real product
automorphisms. Consequently its transport on a single complex scalar fiber
cannot be declared conjugating independently of transport under that square
root. Squaring either one uniform complex-linear or one uniform conjugating
weighted scalar-kernel law gives a complex-linear weighted law.

Together with the literal compact cubic restriction, this rules out both
scalar categories for this square-root symmetry. This is a conditional kernel
extension obstruction: the same complex scalar line, the stated shared kernel
restriction, and transport under this full real symmetry remain explicit.
It does not infer these obligations for every hypothetical DRK candidate.
-/

noncomputable section
namespace Drk.FPL.OctonionicInverterSquare

open OctonionicBoundaryObstruction OctonionicCompactPhaseAudit KernelJetCarrier
open CompactKernelTransportNormalization

/-- Quarter turns on the two negative eigenspace planes of the inverter,
fixing its three positive imaginary axes. -/
-- Review role: SUPPORT | OctonionicInverterSquare.rootVertical
def rootVertical : Vertical ≃ₗ[ℝ] Vertical where
  toFun v := ![v 3, v 1, v 2, -v 0, v 4, v 6, -v 5]
  invFun v := ![-v 3, v 1, v 2, v 0, v 4, -v 6, v 5]
  left_inv v := by funext i; fin_cases i <;> simp
  right_inv v := by funext i; fin_cases i <;> simp
  map_add' v w := by funext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by funext i; fin_cases i <;> simp

/-- A real octonion automorphism whose square is the existing inverter. -/
-- Review role: SUPPORT | OctonionicInverterSquare.inverterRoot
def inverterRoot : Horizontal ≃ₗ[ℝ] Horizontal :=
  (LinearEquiv.refl ℝ ℝ).prodCongr rootVertical

/-- The square root preserves the full imaginary Euclidean pairing. -/
-- Review role: MAIN | OctonionicInverterSquare.root_gram
theorem root_gram (u v : Vertical) : gram (rootVertical u) (rootVertical v) = gram u v := by
  simp [gram, rootVertical, Fin.sum_univ_succ]
  ring

/-- The square root preserves the complete Fano cross product. -/
-- Review role: MAIN | OctonionicInverterSquare.root_cross
theorem root_cross (u v : Vertical) :
    cross (rootVertical u) (rootVertical v) = rootVertical (cross u v) := by
  funext i
  fin_cases i <;> simp [cross, rootVertical] <;> ring

/-- This is a genuine product automorphism, not left multiplication by a
unit octonion or an assumed associative octonion group action. -/
-- Review role: MAIN | OctonionicInverterSquare.root_product
theorem root_product (x y : Horizontal) :
    octMul (inverterRoot x) (inverterRoot y) = inverterRoot (octMul x y) := by
  apply Prod.ext
  · exact congrArg (fun t => x.1 * y.1 - t) (root_gram x.2 y.2)
  · change x.1 • rootVertical y.2 + y.1 • rootVertical x.2 +
        cross (rootVertical x.2) (rootVertical y.2) =
      rootVertical (x.1 • y.2 + y.1 • x.2 + cross x.2 y.2)
    rw [root_cross, map_add, map_add, map_smul, map_smul]

/-- The ordered, vector-valued boundary bracket transports through the root. -/
-- Review role: MAIN | OctonionicInverterSquare.root_bracket
theorem root_bracket (x y : Horizontal) :
    beta (inverterRoot x) (inverterRoot y) = rootVertical (beta x y) := by
  have hc (x : Horizontal) : octConj (inverterRoot x) = inverterRoot (octConj x) := by
    apply Prod.ext
    · rfl
    · exact (map_neg rootVertical x.2).symm
  rw [beta, hc, root_product]
  rfl

/-- The root fixes the real axis, including the normalized base point zero. -/
-- Review role: BRIDGE | OctonionicInverterSquare.root_fixes_real
theorem root_fixes_real (r : ℝ) : inverterRoot (r, 0) = (r, 0) := by
  simp [inverterRoot]

/-- The square is exactly the previously calculated inverter on all coordinates. -/
-- Review role: MAIN | OctonionicInverterSquare.root_square
theorem root_square (x : Horizontal) : inverterRoot (inverterRoot x) = inverter x := by
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i <;> simp [inverterRoot, rootVertical, inverter, inverterVertical]

/-- Four applications restore the whole real carrier. -/
-- Review role: MAIN | OctonionicInverterSquare.root_fourth
theorem root_fourth (x : Horizontal) :
    inverterRoot (inverterRoot (inverterRoot (inverterRoot x))) = x := by
  rw [root_square, root_square, inverter_square]

/-- Squaring a complex-linear weighted transport gives another transport of
that same scalar category, without nonvanishing assumptions on the weights. -/
-- Review role: BRIDGE | OctonionicInverterSquare.linear_transport_square
theorem linear_transport_square {X : Type*} (K : X → X → ℂ) (a : X → ℂ) (f : X → X)
    (h : ∀ x y, K (f x) (f y) = a x * star (a y) * K x y) (x y : X) :
    K (f (f x)) (f (f y)) =
      (a (f x) * a x) * star (a (f y) * a y) * K x y := by
  rw [h, h]
  simp only [star_mul]
  ring

/-- Squaring a conjugating weighted transport is complex-linear, with the
composed weights computed explicitly on the same complex scalar fiber. -/
-- Review role: BRIDGE | OctonionicInverterSquare.conjugating_transport_square
theorem conjugating_transport_square {X : Type*} (K : X → X → ℂ) (a : X → ℂ) (f : X → X)
    (h : ∀ x y, K (f x) (f y) = a x * star (a y) * star (K x y)) (x y : X) :
    K (f (f x)) (f (f y)) =
      (a (f x) * star (a x)) * star (a (f y) * star (a y)) * K x y := by
  rw [h, h]
  simp only [star_mul, star_star]
  ring

/-- Even arbitrary weights cannot make the inverter a complex-linear scalar
transport on a kernel with the stated literal compact restriction. -/
-- Review role: MAIN | OctonionicInverterSquare.no_weighted_inverter_extension
theorem no_weighted_inverter_extension (K : Horizontal → Horizontal → ℂ) (a : Horizontal → ℂ)
    (hrestrict : ∀ z w : Fin 2 → ℂ, K (slice z) (slice w) = kernel true 3 z w)
    (htransport : ∀ x y, K (inverter x) (inverter y) = a x * star (a y) * K x y) :
    False := by
  apply no_weighted_compact_conjugation (fun z => a (slice z))
  intro z w
  have h := htransport (slice z) (slice w)
  rw [inverter_slice, inverter_slice, hrestrict, hrestrict] at h
  exact h

/-- Neither a uniformly complex-linear nor a uniformly scalar-conjugating
weighted law for this product symmetry can extend the literal compact kernel.
The contradiction uses the root twice, so no independently assumed choice
of scalar parity for its square is permitted. -/
-- Review role: MAIN | OctonionicInverterSquare.no_semilinear_compact_extension
theorem no_semilinear_compact_extension (K : Horizontal → Horizontal → ℂ) (a : Horizontal → ℂ)
    (hrestrict : ∀ z w : Fin 2 → ℂ, K (slice z) (slice w) = kernel true 3 z w)
    (htransport :
      (∀ x y, K (inverterRoot x) (inverterRoot y) = a x * star (a y) * K x y) ∨
      (∀ x y, K (inverterRoot x) (inverterRoot y) = a x * star (a y) * star (K x y))) :
    False := by
  rcases htransport with h | h
  · apply no_weighted_inverter_extension K (fun x => a (inverterRoot x) * a x) hrestrict
    intro x y
    simpa only [root_square] using linear_transport_square K a inverterRoot h x y
  · apply no_weighted_inverter_extension K
      (fun x => a (inverterRoot x) * star (a x)) hrestrict
    intro x y
    simpa only [root_square] using conjugating_transport_square K a inverterRoot h x y

end Drk.FPL.OctonionicInverterSquare
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
