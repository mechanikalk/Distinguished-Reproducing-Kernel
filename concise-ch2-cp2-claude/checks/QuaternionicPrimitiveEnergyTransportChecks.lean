import Drk.Papers.NoFreeParameters.QuaternionicPrimitiveEnergyTransport
import Drk.Papers.NoFreeParameters.QuaternionicCubicPositivity

noncomputable section
open Drk.FPL QuaternionicBoundaryObstruction QuaternionicGeneratorContraction
  QuaternionicPrimitiveEnergyTransport
open Quaternion

local notation "ℍ" => Quaternion ℝ

-- The chosen scalar functional really determines the candidate's metric operator.
example (z : Vertical) (x y : ℍ) :
    horizontalGram (fun _ : Fin 1 => right (pure z) x) (fun _ => y) =
      scalarReadout z (beta x y) := bracket_operator_pairing z x y

-- Positive energy verifies nonzero response without selecting one invariant line.
example {z : Vertical} (hz : z ≠ 0) :
    0 < scalarReadout z (contraction (right (pure z))) ∧
      contraction (right (pure z)) ≠ 0 :=
  ⟨contraction_energy_pos hz, contraction_nonzero hz⟩

-- The existing literal full-valued linear evaluation kernel is nonconstant
-- and is returned by this same right-i action.
example : contraction (right (pure ![1, 0, 0])) ≠ 0 := by
  apply contraction_nonzero_of_kernel_return ![1, 0, 0]
    (QuaternionicCubicPositivity.powerKernel 1)
  · refine ⟨1, 1, ?_⟩
    intro heq
    have hreal := congrArg (fun q : ℍ => q.re) heq
    norm_num [QuaternionicCubicPositivity.powerKernel] at hreal
    change (2 : ℝ) = 1 at hreal
    norm_num at hreal
  · intro x y
    have hpure : QuaternionicBoundaryObstruction.pure ![1, 0, 0] = iUnit := rfl
    have hunit : iUnit * star iUnit = (1 : ℍ) := by
      rw [self_mul_star, iUnit_normSq, coe_one]
    have hpair : right (pure ![1, 0, 0]) x *
        star (right (pure ![1, 0, 0]) y) = x * star y := by
      change (x * QuaternionicBoundaryObstruction.pure ![1, 0, 0]) *
        star (y * QuaternionicBoundaryObstruction.pure ![1, 0, 0]) = _
      rw [hpure, star_mul]
      calc
        x * iUnit * (star iUnit * star y) = x * (iUnit * star iUnit) * star y := by
          simp only [mul_assoc]
        _ = x * star y := by rw [hunit, mul_one]
    simp only [QuaternionicCubicPositivity.powerKernel, hpair]

-- Exact kernel return removes the independent nonzero premise at the existing
-- line-exclusion endpoint. Invariance of this SAME calculated contraction line
-- remains explicit; it is not inferred from kernel return or covariance.
example {KernelValue : Type*} (z : Vertical) (K : ℍ → ℍ → KernelValue)
    (hK : ∃ x y, K x y ≠ K 0 0)
    (hreturn : ∀ x y, K (right (pure z) x) (right (pure z) y) = K x y)
    (hline : BoundaryInvariantLine.Invariant unitQuaternionRotations
      (Submodule.span ℝ {contraction (right (pure z))})) : False := by
  apply no_invariant_vertical_line
  apply BoundaryInvariantLine.hasInvariantLine_iff.mpr
  exact ⟨contraction (right (pure z)),
    contraction_nonzero_of_kernel_return z K hK hreturn,
    (BoundaryInvariantLine.invariant_span_singleton_iff _).mp hline⟩

-- The concrete unit rotation moves the nonzero response outside its unoriented line.
example :
    verticalAction unitJ unitJ_normSq (contraction (right iUnit)) ∉
      Submodule.span ℝ {contraction (right iUnit)} := unitJ_contraction_not_in_line

-- The same transformation fixes the radial point and preserves the real metric
-- and vector bracket. It fails only the extra fixed scalar-nullspace condition.
example (x y : Horizontal 1) :
    horizontalConjugation 1 unitJ unitJ_normSq (fun _ => (1 : ℍ)) =
        (fun _ => (1 : ℍ)) ∧
      horizontalGram (horizontalConjugation 1 unitJ unitJ_normSq x)
        (horizontalConjugation 1 unitJ unitJ_normSq y) = horizontalGram x y ∧
      bracket (horizontalConjugation 1 unitJ unitJ_normSq x)
        (horizontalConjugation 1 unitJ unitJ_normSq y) =
          verticalAction unitJ unitJ_normSq (bracket x y) ∧
      radialJet ![1, 0, 0] kUnit = 0 ∧
      radialJet ![1, 0, 0] (conjugation unitJ kUnit) ≠ 0 := by
  refine ⟨?_, horizontalConjugation_preserves_gram unitJ unitJ_normSq x y,
    horizontalConjugation_bracket unitJ unitJ_normSq x y,
    radialJet_nullspace_moves.2.1, ?_⟩
  · simpa using horizontalConjugation_fixes_real unitJ unitJ_normSq
      (fun _ : Fin 1 => (1 : ℝ))
  · rw [radialJet_nullspace_moves.2.2]
    norm_num

#print axioms bracket_operator_pairing
#print axioms contraction_energy
#print axioms contraction_energy_pos
#print axioms contraction_nonzero
#print axioms contraction_nonzero_of_kernel_return
#print axioms scalarReadout_transport
#print axioms unitJ_contraction
#print axioms unitJ_contraction_not_in_line
#print axioms unitJ_scalar_nullspace_moves
#print axioms radialJet_eq
#print axioms radialJet_transport
#print axioms radialJet_nullspace_moves
