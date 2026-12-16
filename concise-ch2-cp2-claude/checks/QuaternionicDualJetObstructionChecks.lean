import Drk.Papers.NoFreeParameters.QuaternionicDualJetObstruction

noncomputable section
open Quaternion
open Drk.FPL.QuaternionicHardyMixedJet Drk.FPL.QuaternionicDualJetObstruction
open Drk.FPL.QuaternionicGeneratorContraction (iUnit jUnit)

-- Phase reversal alone already holds on the actual full imaginary carrier.
example (u v : ℍ) : normSq (phase (mixedForm u v)) =
    normSq (phase (compactForm u v)) := by
  rw [mixed_phase, normSq_neg]

-- Matching metric by a factor three does not match phase by that factor.
example : (∀ u v : ℍ, (mixedForm u v).re = 3 * realPair u v) ∧
    normSq (phase (mixedForm 1 iUnit)) ≠
      (3 : ℝ)^2 * normSq (phase (compactForm 1 iUnit)) := by
  constructor
  · exact mixed_real
  · norm_num [phase, mixedForm, compactForm, iUnit, normSq_def']

-- Both the i and j directions survive: no fixed complex slice is used.
example : compactForm 1 iUnit = iUnit ∧ mixedForm 1 iUnit = -iUnit ∧
    compactForm 1 jUnit = jUnit ∧ mixedForm 1 jUnit = -jUnit := by
  simp [compactForm, mixedForm, iUnit, jUnit]

-- Zero normalization is an actual degenerate control, not excluded by
-- the stronger theorem whose conclusion is precisely c=0.
example : (∀ u v : ℍ, (mixedForm 0 0).re = (0 : ℝ) * realPair u v) ∧
    (∀ u v : ℍ, normSq (phase (mixedForm 0 0)) =
      (0 : ℝ)^2 * normSq (phase (compactForm u v))) := by
  simp [mixedForm, phase]

#print axioms compact_mixed_jet
#print axioms mixed_real
#print axioms mixed_phase
#print axioms phase_normSq
#print axioms compact_phase_normSq
#print axioms hardy_phase_normSq
#print axioms scale_zero_of_metric_phase_match
#print axioms no_nonzero_metric_phase_match
