import Drk.Papers.NoFreeParameters.OctonionicCircleContraction

noncomputable section
open Drk.FPL OctonionicCircleContraction OctonionicBoundaryObstruction
open QuaternionicPhaseEmbedding QuaternionicPhaseCharacter QuaternionicGeneratorContraction

-- The actual Fano slice uses e0,e1,e3 for quaternion i,j,k.
example : quaternionSlice iUnit = (0, ![1, 0, 0, 0, 0, 0, 0]) ∧
    quaternionSlice jUnit = (0, ![0, 1, 0, 0, 0, 0, 0]) := by
  exact ⟨rfl, rfl⟩

-- This is the same complex circle as the existing compact slice.
example : (embedding (circleEmbedding iCircle) : Horizontal) =
    OctonionicCompactPhaseAudit.slice (![Complex.I, 0] : Fin 2 → ℂ) :=
  embedding_circle iCircle

-- The endpoint leaves the original complex line while remaining nonzero.
example : ¬ ∃ z : ℂ, (embedding jPhase : Horizontal) =
    OctonionicCompactPhaseAudit.slice (![z, 0] : Fin 2 → ℂ) := by
  rintro ⟨z, hz⟩
  have h := congrArg (fun x : Horizontal => x.2 1) hz
  norm_num [embedding, quaternionSlice, jPhase, jUnit,
    OctonionicCompactPhaseAudit.slice] at h

-- Nonvanishing is retained at every point of the explicit contraction.
example (s : ℝ) (ζ : unitary ℂ) :
    quaternionSlice (QuaternionicCircleContraction.contraction s ζ : Quaternion ℝ) ≠ 0 :=
  quaternionSlice_unit_ne_zero _

-- The inverse cubic transition is excluded without a character assumption.
example (g : Punctured → ℂ) (hc : Continuous g) (hn : ∀ q, g q ≠ 0)
    (h : ∀ t : ℝ,
      g (embedding (circleEmbedding (ActualPhaseCharacter.realPhase t))) =
        Complex.exp (((-3 * t : ℝ) : ℂ) * Complex.I)) : False := by
  apply no_nonzero_circle_weight (-3) (by norm_num) g hc hn
  simpa using h

-- The positive cubic orientation has the identical obstruction.
example (g : Punctured → ℂ) (hc : Continuous g) (hn : ∀ q, g q ≠ 0)
    (h : ∀ t : ℝ,
      g (embedding (circleEmbedding (ActualPhaseCharacter.realPhase t))) =
        Complex.exp (((3 * t : ℝ) : ℂ) * Complex.I)) : False := by
  exact no_nonzero_circle_weight 3 (by norm_num) g hc hn h

-- Zero weight extends; the nonzero-weight premise is essential.
example : ∃ g : Punctured → ℂ, Continuous g ∧ (∀ q, g q ≠ 0) ∧
    ∀ t : ℝ, g (embedding (circleEmbedding (ActualPhaseCharacter.realPhase t))) =
      Complex.exp (((0 * t : ℝ) : ℂ) * Complex.I) := by
  exact ⟨fun _ => 1, continuous_const, fun _ => one_ne_zero, by simp⟩

#print axioms quaternionSlice_eq_slice
#print axioms quaternionSlice_injective
#print axioms quaternionSlice_continuous
#print axioms quaternionSlice_unit_ne_zero
#print axioms embedding_continuous
#print axioms embedding_circle
#print axioms contraction_endpoints
#print axioms contraction_continuous
#print axioms no_nonzero_circle_weight
