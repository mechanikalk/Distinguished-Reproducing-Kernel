import Drk.Papers.NoFreeParameters.QuaternionicInverterSquare

noncomputable section
open Drk.FPL QuaternionicBoundaryObstruction QuaternionicGeneratorContraction
open QuaternionicInverterSquare KernelJetCarrier

-- The smallest nonzero quaternionic horizontal carrier already contains
-- the whole four-real-coordinate compact chart injectively.
example : Function.Injective (slice (0 : Fin 1)) := slice_injective 0

-- The actual root maps i to -k, then to -i, and returns after four steps.
-- This is calculated inside a single quaternionic coordinate.
example :
    inverterRoot 1 (slice (0 : Fin 1) (![Complex.I, 0] : Fin 2 → ℂ)) =
      slice 0 (![0, -Complex.I] : Fin 2 → ℂ) ∧
    inverterRoot 1 (inverterRoot 1 (slice (0 : Fin 1) (![Complex.I, 0] : Fin 2 → ℂ))) =
      slice 0 (![-Complex.I, 0] : Fin 2 → ℂ) ∧
    inverterRoot 1 (inverterRoot 1 (inverterRoot 1 (inverterRoot 1
      (slice (0 : Fin 1) (![Complex.I, 0] : Fin 2 → ℂ))))) =
        slice 0 (![Complex.I, 0] : Fin 2 → ℂ) := by
  refine ⟨?_, ?_, root_fourth _⟩
  · funext i
    fin_cases i
    change conjugation unitJ _ = _
    rw [root_coordinates]
    apply Quaternion.ext <;> simp [slice, scalarSlice]
  · rw [root_square, inverter_slice]
    congr 1
    funext i
    fin_cases i <;> simp

-- The chart preserves its full real metric; it is not a rank-one encoding.
example :
    horizontalGram
      (slice (0 : Fin 1) (![1, 0] : Fin 2 → ℂ))
      (slice (0 : Fin 1) (![1, 0] : Fin 2 → ℂ)) = 1 ∧
    horizontalGram
      (slice (0 : Fin 1) (![1, 0] : Fin 2 → ℂ))
      (slice (0 : Fin 1) (![0, 1] : Fin 2 → ℂ)) = 0 := by
  constructor <;> rw [slice_gram] <;> simp

-- The same input real axis is fixed while the phase partner moves.
example :
    inverterRoot 1 (slice (0 : Fin 1) (![1, 0] : Fin 2 → ℂ)) =
      slice 0 (![1, 0] : Fin 2 → ℂ) ∧
    inverterRoot 1 (slice (0 : Fin 1) (![Complex.I, 0] : Fin 2 → ℂ)) ≠
      slice 0 (![Complex.I, 0] : Fin 2 → ℂ) := by
  constructor
  · funext i
    fin_cases i
    change conjugation unitJ _ = _
    rw [root_coordinates]
    apply Quaternion.ext <;> simp [slice, scalarSlice]
  · intro h
    have hi := congrArg (fun x : Horizontal 1 => (x 0).imI) h
    change (conjugation unitJ _).imI = _ at hi
    rw [root_coordinates] at hi
    norm_num [slice, scalarSlice] at hi

-- The carrier size is arbitrary: only an existing coordinate is required.
-- Both possible uniform scalar parities of the root are excluded without
-- separately prescribing the parity of its square.
example {m : ℕ} (a : Fin m) (K : Horizontal m → Horizontal m → ℂ)
    (weight : Horizontal m → ℂ)
    (hrestrict : ∀ z w : Fin 2 → ℂ, K (slice a z) (slice a w) = kernel true 3 z w)
    (hroot :
      (∀ x y, K (inverterRoot m x) (inverterRoot m y) =
        weight x * star (weight y) * K x y) ∨
      (∀ x y, K (inverterRoot m x) (inverterRoot m y) =
        weight x * star (weight y) * star (K x y))) : False :=
  no_semilinear_compact_extension a K weight hrestrict hroot

-- In particular an unweighted scalar kernel with the shared restriction
-- cannot be invariant under the root even in horizontal dimension one.
example (K : Horizontal 1 → Horizontal 1 → ℂ)
    (hrestrict : ∀ z w : Fin 2 → ℂ, K (slice 0 z) (slice 0 w) = kernel true 3 z w)
    (hroot : ∀ x y, K (inverterRoot 1 x) (inverterRoot 1 y) = K x y) : False := by
  apply no_semilinear_compact_extension (0 : Fin 1) K (fun _ => 1) hrestrict
  left
  intro x y
  simpa using hroot x y

#print axioms root_coordinates
#print axioms root_product
#print axioms root_gram
#print axioms root_bracket
#print axioms root_fixes_real
#print axioms root_square
#print axioms root_fourth
#print axioms slice_injective
#print axioms slice_gram
#print axioms inverter_slice
#print axioms no_weighted_inverter_extension
#print axioms no_semilinear_compact_extension
