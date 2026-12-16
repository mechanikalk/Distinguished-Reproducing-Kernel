import Drk.Papers.NoFreeParameters.QuaternionicPhaseEmbedding
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Homotopy.Contractible

/-!
An explicit free null-homotopy of the standard complex circle inside the
actual unit quaternion group. The formula contracts the circle to j through
unit quaternions, by moving in the orthogonal j direction. Continuity and
unit norm are calculated, rather than assumed as topological premises.

The base point moves during the contraction; its two loop endpoints remain
equal at every stage. This geometric calculation does not supply a candidate
scalar-line transport or a DRK identification of the compact transition.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 80000
namespace Drk.FPL.QuaternionicCircleContraction

open Quaternion QuaternionicPhaseEmbedding QuaternionicPhaseCharacter
open QuaternionicGeneratorContraction
open scoped unitInterval

/-- Rotate the complex circle into the real j-axis. The formula makes
sense for every real contraction parameter and always has unit norm. -/
-- Review role: SUPPORT | QuaternionicCircleContraction.contractionValue
def contractionValue (s : ℝ) (ζ : unitary ℂ) : ℍ :=
  Real.cos (Real.pi * s / 2) • complexScalar (ζ : ℂ) +
    Real.sin (Real.pi * s / 2) • jUnit

/-- The explicit contraction never crosses zero: its norm square is one. -/
-- Review role: MAIN | QuaternionicCircleContraction.contraction_normSq
theorem contraction_normSq (s : ℝ) (ζ : unitary ℂ) :
    Quaternion.normSq (contractionValue s ζ) = 1 := by
  have hz : (ζ : ℂ).re ^ 2 + (ζ : ℂ).im ^ 2 = 1 := by
    have h := congrArg Complex.re ζ.property.1
    simpa [Complex.mul_re, pow_two] using h
  have ht := Real.sin_sq_add_cos_sq (Real.pi * s / 2)
  rw [Quaternion.normSq_def']
  dsimp [contractionValue, complexScalar, jUnit]
  simp only [mul_zero, mul_one, add_zero, zero_add]
  change (Real.cos (Real.pi * s / 2) * (ζ : ℂ).re) ^ 2 +
    (Real.cos (Real.pi * s / 2) * (ζ : ℂ).im) ^ 2 +
    Real.sin (Real.pi * s / 2) ^ 2 + 0 ^ 2 = 1
  nlinarith [congrArg (fun r : ℝ => Real.cos (Real.pi * s / 2) ^ 2 * r) hz]

private theorem complexScalar_continuous : Continuous (complexScalar : ℂ → ℍ) := by
  change Continuous (Quaternion.ofComplex : ℂ → ℍ)
  exact Quaternion.ofComplex.toLinearMap.continuous_of_finiteDimensional

/-- Continuity is proved in the genuine quaternion norm topology. -/
-- Review role: BRIDGE | QuaternionicCircleContraction.contractionValue_continuous
theorem contractionValue_continuous :
    Continuous (fun p : ℝ × unitary ℂ => contractionValue p.1 p.2) := by
  unfold contractionValue
  exact ((Real.continuous_cos.comp ((continuous_const.mul continuous_fst).div_const 2)).smul
    (complexScalar_continuous.comp (continuous_subtype_val.comp continuous_snd))).add
      ((Real.continuous_sin.comp ((continuous_const.mul continuous_fst).div_const 2)).smul
        continuous_const)

/-- Bundle the calculated path in the existing unit quaternion group. -/
-- Review role: SUPPORT | QuaternionicCircleContraction.contraction
def contraction (s : ℝ) (ζ : unitary ℂ) : PhaseGroup :=
  ⟨contractionValue s ζ, by
    constructor
    · rw [Quaternion.star_mul_self, contraction_normSq]
      rfl
    · rw [Quaternion.self_mul_star, contraction_normSq]
      rfl⟩

-- Review role: BRIDGE | QuaternionicCircleContraction.contraction_continuous
theorem contraction_continuous :
    Continuous (fun p : ℝ × unitary ℂ => contraction p.1 p.2) :=
  contractionValue_continuous.subtype_mk _

/-- The starting circle is the SAME existing circleEmbedding, not a
balanced representation or a different circle in the quaternion group. -/
-- Review role: MAIN | QuaternionicCircleContraction.contraction_zero
theorem contraction_zero (ζ : unitary ℂ) : contraction 0 ζ = circleEmbedding ζ := by
  apply Subtype.ext
  simp [contraction, contractionValue, circleEmbedding]

/-- Every point of the circle reaches the same unit quaternion j. -/
-- Review role: MAIN | QuaternionicCircleContraction.contraction_one
theorem contraction_one (ζ : unitary ℂ) : contraction 1 ζ = jPhase := by
  apply Subtype.ext
  simp [contraction, contractionValue, jPhase]

private theorem realPhase_continuous : Continuous ActualPhaseCharacter.realPhase := by
  apply Continuous.subtype_mk
  change Continuous (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
  fun_prop

/-- Parametrize the contracted circle once over each closed interval. -/
-- Review role: SUPPORT | QuaternionicCircleContraction.loopContraction
def loopContraction (p : unitInterval × unitInterval) : PhaseGroup :=
  contraction p.1 (ActualPhaseCharacter.realPhase (2 * Real.pi * (p.2 : ℝ)))

-- Review role: MAIN | QuaternionicCircleContraction.loopContraction_continuous
theorem loopContraction_continuous : Continuous loopContraction := by
  have hs : Continuous (fun p : unitInterval × unitInterval => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have ht : Continuous (fun p : unitInterval × unitInterval =>
      ActualPhaseCharacter.realPhase (2 * Real.pi * (p.2 : ℝ))) :=
    realPhase_continuous.comp (by fun_prop)
  have hc : Continuous (fun p : unitInterval × unitInterval =>
      complexScalar (ActualPhaseCharacter.realPhase (2 * Real.pi * (p.2 : ℝ)) : ℂ)) :=
    complexScalar_continuous.comp (continuous_subtype_val.comp ht)
  apply Continuous.subtype_mk
  change Continuous (fun p : unitInterval × unitInterval =>
    contractionValue p.1 (ActualPhaseCharacter.realPhase (2 * Real.pi * (p.2 : ℝ))))
  unfold contractionValue
  exact ((Real.continuous_cos.comp ((continuous_const.mul hs).div_const 2)).smul hc).add
    ((Real.continuous_sin.comp ((continuous_const.mul hs).div_const 2)).smul continuous_const)

-- Review role: MAIN | QuaternionicCircleContraction.loopContraction_start
theorem loopContraction_start (t : unitInterval) :
    loopContraction (0, t) =
      circleEmbedding (ActualPhaseCharacter.realPhase (2 * Real.pi * (t : ℝ))) :=
  contraction_zero _

-- Review role: MAIN | QuaternionicCircleContraction.loopContraction_finish
theorem loopContraction_finish (t : unitInterval) : loopContraction (1, t) = jPhase :=
  contraction_one _

/-- The homotopy is through closed loops. Their common base point may move. -/
-- Review role: MAIN | QuaternionicCircleContraction.loopContraction_closed
theorem loopContraction_closed (s : unitInterval) :
    loopContraction (s, 1) = loopContraction (s, 0) := by
  unfold loopContraction
  congr 1
  apply Subtype.ext
  change Complex.exp (((2 * Real.pi * (1 : ℝ) : ℝ) : ℂ) * Complex.I) =
    Complex.exp (((2 * Real.pi * (0 : ℝ) : ℝ) : ℂ) * Complex.I)
  norm_num

end Drk.FPL.QuaternionicCircleContraction
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
