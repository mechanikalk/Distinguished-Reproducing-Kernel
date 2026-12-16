import Drk.Papers.NoFreeParameters.QuaternionicCircleContraction

noncomputable section
open Drk.FPL QuaternionicCircleContraction QuaternionicPhaseEmbedding
open QuaternionicPhaseCharacter QuaternionicGeneratorContraction

-- The contracted circle is the established input circle: its quarter is i.
example : contraction 0 iCircle = iPhase := by
  rw [contraction_zero, circleEmbedding_i]

-- The path is genuinely inside the quaternionic units, even between endpoints.
example (s : ℝ) (ζ : unitary ℂ) :
    Quaternion.normSq (contractionValue s ζ) = 1 ∧ contractionValue s ζ ≠ 0 := by
  refine ⟨contraction_normSq s ζ, ?_⟩
  intro hzero
  have h := contraction_normSq s ζ
  rw [hzero] at h
  norm_num at h

-- The contraction must leave the original complex slice; its endpoint j
-- cannot be any complexScalar z. No contraction within C* is being claimed.
example : ¬ ∃ z : ℂ, ((contraction 1 iCircle : PhaseGroup) : Quaternion ℝ) =
    complexScalar z := by
  rintro ⟨z, hz⟩
  rw [contraction_one] at hz
  have h := congrArg (fun q : Quaternion ℝ => q.imJ) hz
  norm_num [jPhase, jUnit, complexScalar] at h

-- This is a free, rather than fixed-basepoint, null-homotopy.
example : contraction 0 (1 : unitary ℂ) ≠ contraction 1 (1 : unitary ℂ) := by
  rw [contraction_zero, contraction_one]
  intro heq
  have h := congrArg (fun q : PhaseGroup => (q : Quaternion ℝ).imJ) heq
  norm_num [circleEmbedding, complexScalar, jPhase, jUnit] at h

-- Every intermediate stage is a closed loop, and the last loop is constant.
example (s t : unitInterval) :
    loopContraction (s, 1) = loopContraction (s, 0) ∧
    loopContraction (1, t) = loopContraction (1, 0) := by
  exact ⟨loopContraction_closed s,
    (loopContraction_finish t).trans (loopContraction_finish 0).symm⟩

#print axioms contraction_normSq
#print axioms contractionValue_continuous
#print axioms contraction_continuous
#print axioms contraction_zero
#print axioms contraction_one
#print axioms loopContraction_continuous
#print axioms loopContraction_start
#print axioms loopContraction_finish
#print axioms loopContraction_closed
