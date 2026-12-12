import Drk.Papers.NoFreeParameters.QuaternionicHardyMixedJet
import Drk.Papers.NoFreeParameters.QuaternionicRadialGaugeAudit

/-!
The actual compact gauged tautological jet and literal noncompact cubic
endpoint cannot be identified by one nonzero normalization while preserving
both the metric and phase magnitude. This remains true for any relabeling
of tangent directions, not merely a scalar homothety. Phase reversal and
orthogonal value-frame changes do not remove the norm obstruction.

This compares TWO SPECIFIED kernels. Geometric Cartan duality alone does not
supply the common evaluation-jet identification used by the contradiction.
Other positive finite evaluation models are not ruled out here. In particular,
no ambient scalar-field exclusion is inferred from this comparison.
-/
noncomputable section
namespace Drk.FPL.QuaternionicDualJetObstruction
open Quaternion QuaternionicHardyMixedJet
open QuaternionicGeneratorContraction (iUnit)

-- Review role: SUPPORT | QuaternionicDualJetObstruction.compactForm
def compactForm (u v : ℍ) : ℍ := star u * v

-- Review role: SUPPORT | QuaternionicDualJetObstruction.realPair
def realPair (u v : ℍ) : ℝ := (compactForm u v).re

-- Review role: SUPPORT | QuaternionicDualJetObstruction.phase
def phase (q : ℍ) : ℍ := q - (q.re : ℍ)

/-- This is the actual gauged compact kernel derivative in the conjugated
label convention, not an independently selected tangent tensor. -/
-- Review role: MAIN | QuaternionicDualJetObstruction.compact_mixed_jet
theorem compact_mixed_jet (u v : ℍ) :
    HasDerivAt (fun s : ℝ => deriv (fun t : ℝ =>
      QuaternionicRadialGaugeAudit.gaugedKernel (s • star u) (t • star v)) 0)
      (compactForm u v) 0 := by
  simpa only [compactForm, star_star] using
    QuaternionicRadialGaugeAudit.mixed_jet (star u) (star v)

-- Review role: MAIN | QuaternionicDualJetObstruction.mixed_real
theorem mixed_real (u v : ℍ) : (mixedForm u v).re = 3 * realPair u v := by
  simp [mixedForm, realPair, compactForm]
  ring

/-- The phase curvature already has the compact-dual sign. -/
-- Review role: MAIN | QuaternionicDualJetObstruction.mixed_phase
theorem mixed_phase (u v : ℍ) : phase (mixedForm u v) = -phase (compactForm u v) := by
  ext <;> simp [phase, mixedForm, compactForm]

-- Review role: BRIDGE | QuaternionicDualJetObstruction.phase_normSq
theorem phase_normSq (q : ℍ) : normSq (phase q) = normSq q - q.re ^ 2 := by
  simp [phase, normSq_def']
  ring

-- Review role: MAIN | QuaternionicDualJetObstruction.compact_phase_normSq
theorem compact_phase_normSq (u v : ℍ) :
    normSq (phase (compactForm u v)) = normSq u * normSq v - realPair u v ^ 2 := by
  rw [phase_normSq]
  simp only [compactForm, map_mul, normSq_star, realPair]

-- Review role: MAIN | QuaternionicDualJetObstruction.hardy_phase_normSq
theorem hardy_phase_normSq (u v : ℍ) :
    normSq (phase (mixedForm u v)) = normSq u * normSq v - realPair u v ^ 2 := by
  rw [mixed_phase, normSq_neg, compact_phase_normSq]

/-- No common nonzero normalization can match metric and phase magnitude
simultaneously for this pair. The phase condition permits either sign and
any norm-preserving change of the complete real value frame. -/
-- Review role: MAIN | QuaternionicDualJetObstruction.scale_zero_of_metric_phase_match
theorem scale_zero_of_metric_phase_match (A : ℍ → ℍ) (c : ℝ)
    (hmetric : ∀ u v, (mixedForm (A u) (A v)).re = c * realPair u v)
    (hphase : ∀ u v, normSq (phase (mixedForm (A u) (A v))) =
      c ^ 2 * normSq (phase (compactForm u v))) : c = 0 := by
  have h11 : realPair 1 1 = 1 := by norm_num [realPair, compactForm]
  have hii : realPair iUnit iUnit = 1 := by norm_num [realPair, compactForm, iUnit]
  have h1i : realPair 1 iUnit = 0 := by norm_num [realPair, compactForm, iUnit]
  have hiN : normSq iUnit = 1 := by norm_num [iUnit, normSq_def']
  have h1 := hmetric 1 1
  have hi := hmetric iUnit iUnit
  have hcross := hmetric 1 iUnit
  rw [mixed_diagonal] at h1 hi
  simp only [Quaternion.re_coe, h11, hii, mul_one] at h1 hi
  rw [mixed_real, h1i, mul_zero] at hcross
  have hz : realPair (A 1) (A iUnit) = 0 := by linarith
  have hp := hphase 1 iUnit
  rw [hardy_phase_normSq, compact_phase_normSq, hz, h1i, hiN] at hp
  norm_num only [map_one, zero_pow (by decide : 2 ≠ 0), sub_zero, mul_one] at hp
  have ha : normSq (A 1) = c / 3 := by linarith
  have hb : normSq (A iUnit) = c / 3 := by linarith
  rw [ha, hb] at hp
  nlinarith [sq_nonneg c]

/-- A nontrivial common metric/phase identification is therefore impossible
for these two actual jets. It is not a theorem that duality requires one. -/
-- Review role: MAIN | QuaternionicDualJetObstruction.no_nonzero_metric_phase_match
theorem no_nonzero_metric_phase_match (A : ℍ → ℍ) (c : ℝ) (hc : c ≠ 0)
    (hmetric : ∀ u v, (mixedForm (A u) (A v)).re = c * realPair u v)
    (hphase : ∀ u v, normSq (phase (mixedForm (A u) (A v))) =
      c ^ 2 * normSq (phase (compactForm u v))) : False :=
  hc (scale_zero_of_metric_phase_match A c hmetric hphase)

end Drk.FPL.QuaternionicDualJetObstruction
