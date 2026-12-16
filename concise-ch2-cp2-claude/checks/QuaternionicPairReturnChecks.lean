-- Review setup: SUPPORT | unnamed examples and local setup; roles: docs/lean-review-roles.md
import Drk.Papers.NoFreeParameters.QuaternionicPairReturn

/-! Full tangent controls for the calculated quaternionic pair. The H² example
satisfies the square relation, while the abstract zero-left-part example shows
why arbitrary right multiplication cannot replace an actual pair. -/
noncomputable section
open Drk.FPL.QuaternionicPairReturn
open Drk.FPL.QuaternionicGeneratorContraction Quaternion
local notation "ℍ" => Quaternion ℝ

/-- Positive control: the real coordinate pair in H² has its full tangent square -I. -/
private lemma real_pair_action (x : Fin 2 → ℍ) :
    tangentAction (pairOperator ![1, 0] ![0, 1]) (pairCorrection ![1, 0] ![0, 1]) x =
      ![x 1, -x 0] := by
  funext i
  fin_cases i <;>
    simp [tangentAction, pairOperator_apply, pairBlock, pairCorrection, rightScalar,
      Fin.sum_univ_two]
  apply Quaternion.ext <;> norm_num

example (x : Fin 2 → ℍ) :
    tangentAction (pairOperator ![1, 0] ![0, 1]) (pairCorrection ![1, 0] ![0, 1])
      (tangentAction (pairOperator ![1, 0] ![0, 1])
        (pairCorrection ![1, 0] ![0, 1]) x) = (-1 : ℝ) • x := by
  rw [real_pair_action, real_pair_action]
  funext i
  fin_cases i <;> simp <;> apply Quaternion.ext <;> norm_num

example (x : Fin 1 → ℍ) :
    tangentAction 0 iUnit (tangentAction 0 iUnit x) = (-1 : ℝ) • x := by
  funext i
  simp only [tangentAction, LinearMap.zero_apply, zero_sub, Pi.neg_apply,
    rightScalar, Pi.smul_apply]
  apply Quaternion.ext <;> simp [iUnit]

example : iUnit ≠ 0 := by
  intro h
  have hi := congrArg (fun q : ℍ => q.imI) h
  norm_num [iUnit] at hi


-- The strongest conclusion consumes the same actual pair and its quadratic;
-- there is no independent nonzero A, trace balance or carrier-rank premise.
example {m : ℕ} (u v : Fin m → ℍ) (c : ℝ)
    (hquad : ∀ x, tangentAction (pairOperator u v) (pairCorrection u v)
      (tangentAction (pairOperator u v) (pairCorrection u v) x) = c • x) :
    pairCorrection u v = 0 := pairCorrection_eq_zero_of_quadratic u v c hquad

example {m : ℕ} (u v : Fin m → ℍ) (c : ℝ) (hc : c ≠ 0)
    (hquad : ∀ x, tangentAction (pairOperator u v) (pairCorrection u v)
      (tangentAction (pairOperator u v) (pairCorrection u v) x) = c • x) :
    m ≤ 2 := by
  simpa only [Fintype.card_fin] using dimension_le_two u v c hc hquad

-- The zero scalar is allowed for correction vanishing but cannot bound dimension.
example : pairCorrection (0 : Fin 3 → ℍ) 0 = 0 := by
  simp [pairCorrection]

example (x : Fin 3 → ℍ) :
    tangentAction (pairOperator 0 0) (pairCorrection (0 : Fin 3 → ℍ) 0)
      (tangentAction (pairOperator 0 0) (pairCorrection (0 : Fin 3 → ℍ) 0) x) = (0 : ℝ) • x := by
  funext i
  simp [tangentAction, pairOperator_apply, pairBlock, pairCorrection, rightScalar]
  apply Quaternion.ext <;> simp

#print axioms correction_eq_zero_of_quadratic
#print axioms pairOperator_apply
#print axioms pairCorrection_eq_zero_of_quadratic
#print axioms dimension_le_two
#print axioms displacement_commutator
#print axioms double_commutator_tangent
