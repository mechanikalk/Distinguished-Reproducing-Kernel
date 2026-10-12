import Drk.Papers.NoFreeParameters.QuaternionicContactPullback

noncomputable section
open Drk.FPL QuaternionicBoundaryObstruction QuaternionicGeneratorContraction
  QuaternionicPrimitiveEnergyTransport QuaternionicContactPullback
open Quaternion

local notation "ℍ" => Quaternion ℝ

-- Contact-energy agreement and a nonzero primitive response hold on the slice.
example (z w : ℂ) :
    scalarReadout ![1, 0, 0] (beta (horizontalMap z) (horizontalMap w)) =
      (star z * w).im := scalar_energy_pullback z w

example :
    scalarReadout ![1, 0, 0]
      (beta (horizontalMap 1) (horizontalMap Complex.I)) ≠ 0 := by
  rw [scalar_energy_nonzero]
  norm_num

-- The candidate symmetry preserves its real metric and vector bracket, fixes
-- the radial point, but has no lift through this energy-preserving slice.
example (x y : Horizontal 1) :
    conjugation unitJ (1 : ℍ) = 1 ∧
      horizontalGram (horizontalConjugation 1 unitJ unitJ_normSq x)
        (horizontalConjugation 1 unitJ unitJ_normSq y) = horizontalGram x y ∧
      bracket (horizontalConjugation 1 unitJ unitJ_normSq x)
        (horizontalConjugation 1 unitJ unitJ_normSq y) =
          verticalAction unitJ unitJ_normSq (bracket x y) ∧
      ¬ ∃ U : ℂ → ℂ, ∀ z,
        conjugation unitJ (horizontalMap z) = horizontalMap (U z) := by
  exact ⟨by simpa using conjugation_fixes_real unitJ unitJ_normSq 1,
    horizontalConjugation_preserves_gram unitJ unitJ_normSq x y,
    horizontalConjugation_bracket unitJ unitJ_normSq x y, no_unitJ_lift⟩

#print axioms bracket_pullback
#print axioms scalar_energy_pullback
#print axioms actual_energy_pullback
#print axioms metric_pullback
#print axioms scalar_energy_nonzero
#print axioms horizontalMap_not_surjective
#print axioms unitJ_moves_imaginary
#print axioms unitJ_moves_outside_slice
#print axioms no_unitJ_lift
#print axioms transported_scalar_energy_zero
