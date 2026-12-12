import Drk.Papers.NoFreeParameters.ArithmeticGammaFactorization
import Drk.Papers.NoFreeParameters.BoostAtomicSupport

/-!
Exact scalar closure identities for the degree-three boost reflection.

These are identities of natural Mellin amplitudes `ℝ → ℂ`: in this
normalization the reflection multiplier is `gammaPhase (3 / 2)`.
They do not assert that an additional dual-return condition is supplied
by the full DRK datum, nor that a point-frequency amplitude is an L² vector.
In particular, the paired-band calculation below is finite-dimensional
algebra on the formal frequencies `γ` and `-γ`.
-/

noncomputable section
namespace Drk.FPL.BoostReflectionClosure

open ArithmeticGammaFactorization MeasureTheory Filter

/-- The calculated degree-three Mellin reflection multiplier. -/
-- Review role: SUPPORT | BoostReflectionClosure.reflectionPhase
def reflectionPhase (γ : ℝ) : ℂ := gammaPhase (3 / 2) γ

-- Review role: BRIDGE | BoostReflectionClosure.reflectionPhase_reversal
theorem reflectionPhase_reversal (γ : ℝ) :
    reflectionPhase γ * reflectionPhase (-γ) = 1 := by
  exact gammaPhase_reversal (3 / 2) γ (by norm_num)

-- Review role: SUPPORT | BoostReflectionClosure.reflectionPhase_ne_zero
theorem reflectionPhase_ne_zero (γ : ℝ) : reflectionPhase γ ≠ 0 :=
  gammaPhase_ne_zero (3 / 2) γ (by norm_num)

/-- The positive-sign spectral convention for boost translation. -/
-- Review role: SUPPORT | BoostReflectionClosure.flowPhase
def flowPhase (t γ : ℝ) : ℂ := Complex.exp (Complex.I * ((t * γ : ℝ) : ℂ))

-- Review role: SUPPORT | BoostReflectionClosure.flowPhase_add
theorem flowPhase_add (t u γ : ℝ) :
    flowPhase (t + u) γ = flowPhase t γ * flowPhase u γ := by
  unfold flowPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

-- Review role: SUPPORT | BoostReflectionClosure.flowPhase_zero
theorem flowPhase_zero (γ : ℝ) : flowPhase 0 γ = 1 := by
  simp [flowPhase]

-- Review role: SUPPORT | BoostReflectionClosure.flowPhase_neg_frequency
theorem flowPhase_neg_frequency (t γ : ℝ) :
    flowPhase t (-γ) = flowPhase (-t) γ := by
  simp [flowPhase]

/-- Spectral translation on natural Mellin amplitudes. -/
-- Review role: SUPPORT | BoostReflectionClosure.spectralFlow
def spectralFlow (t : ℝ) (f : ℝ → ℂ) (γ : ℝ) : ℂ := flowPhase t γ * f γ

/-- The actual degree-three scalar reflection, in natural Mellin coordinates. -/
-- Review role: SUPPORT | BoostReflectionClosure.reflection
def reflection (f : ℝ → ℂ) (γ : ℝ) : ℂ := reflectionPhase γ * f (-γ)

-- Review role: BRIDGE | BoostReflectionClosure.spectralFlow_add
theorem spectralFlow_add (t u : ℝ) (f : ℝ → ℂ) :
    spectralFlow t (spectralFlow u f) = spectralFlow (t + u) f := by
  funext γ
  simp only [spectralFlow, flowPhase_add, mul_assoc]

-- Review role: SUPPORT | BoostReflectionClosure.spectralFlow_zero
theorem spectralFlow_zero (f : ℝ → ℂ) : spectralFlow 0 f = f := by
  funext γ
  simp [spectralFlow, flowPhase_zero]

/-- Gamma reversal makes the full reflection an involution. -/
-- Review role: BRIDGE | BoostReflectionClosure.reflection_involutive
theorem reflection_involutive (f : ℝ → ℂ) : reflection (reflection f) = f := by
  funext γ
  simp only [reflection, neg_neg, ← mul_assoc, reflectionPhase_reversal, one_mul]

/-- Reflection reverses the boost parameter, including the gamma multiplier. -/
-- Review role: BRIDGE | BoostReflectionClosure.reflection_spectralFlow
theorem reflection_spectralFlow (t : ℝ) (f : ℝ → ℂ) :
    reflection (spectralFlow t f) = spectralFlow (-t) (reflection f) := by
  funext γ
  simp only [reflection, spectralFlow, flowPhase_neg_frequency]
  ring

/-- A translated choice of reflection origin. -/
-- Review role: SUPPORT | BoostReflectionClosure.shiftedReflection
def shiftedReflection (t : ℝ) (f : ℝ → ℂ) : ℝ → ℂ :=
  spectralFlow t (reflection f)

/-- Two reflected returns cancel their gamma factors and yield a boost. -/
-- Review role: BRIDGE | BoostReflectionClosure.shiftedReflection_comp
theorem shiftedReflection_comp (t u : ℝ) (f : ℝ → ℂ) :
    shiftedReflection t (shiftedReflection u f) = spectralFlow (t - u) f := by
  unfold shiftedReflection
  rw [reflection_spectralFlow, reflection_involutive, spectralFlow_add, sub_eq_add_neg]

-- Review role: BRIDGE | BoostReflectionClosure.shiftedReflection_involutive
theorem shiftedReflection_involutive (t : ℝ) (f : ℝ → ℂ) :
    shiftedReflection t (shiftedReflection t f) = f := by
  rw [shiftedReflection_comp, sub_self, spectralFlow_zero]

/-- Imposing two reflection fixedness conditions is equivalent to one
reflection condition together with a boost period. -/
-- Review role: BRIDGE | BoostReflectionClosure.two_reflections_fixed_iff
theorem two_reflections_fixed_iff (t u : ℝ) (f : ℝ → ℂ) :
    (shiftedReflection t f = f ∧ shiftedReflection u f = f) ↔
      (shiftedReflection u f = f ∧ spectralFlow (t - u) f = f) := by
  constructor
  · rintro ⟨ht, hu⟩
    refine ⟨hu, ?_⟩
    rw [← shiftedReflection_comp t u f, hu, ht]
  · rintro ⟨hu, hflow⟩
    refine ⟨?_, hu⟩
    calc
      shiftedReflection t f = shiftedReflection t (shiftedReflection u f) := by rw [hu]
      _ = spectralFlow (t - u) f := shiftedReflection_comp t u f
      _ = f := hflow

/-- Pointwise fixedness under a double return is exactly a spectral support
condition; no arithmetic zero equation appears in this calculation. -/
-- Review role: BRIDGE | BoostReflectionClosure.double_return_fixed_iff
theorem double_return_fixed_iff (t u : ℝ) (f : ℝ → ℂ) :
    shiftedReflection t (shiftedReflection u f) = f ↔
      ∀ γ : ℝ, (flowPhase (t - u) γ - 1) * f γ = 0 := by
  rw [shiftedReflection_comp]
  constructor
  · intro h γ
    have hγ := congrFun h γ
    change flowPhase (t - u) γ * f γ = f γ at hγ
    simpa only [sub_mul, one_mul] using sub_eq_zero.mpr hγ
  · intro h
    funext γ
    change flowPhase (t - u) γ * f γ = f γ
    apply sub_eq_zero.mp
    simpa only [sub_mul, one_mul] using h γ

/-- Almost-everywhere fixedness under two composed reflections at distinct
parameters is zero in any atomless spectral measure. The gamma factors cancel
before this measure-theoretic argument; no continuity of a decoder is used. -/
-- Review role: MAIN | BoostReflectionClosure.ae_zero_of_double_return_ae
theorem ae_zero_of_double_return_ae (μ : Measure ℝ) [NoAtoms μ]
    (t u : ℝ) (htu : t ≠ u) (f : ℝ → ℂ)
    (hfixed : shiftedReflection t (shiftedReflection u f) =ᵐ[μ] f) :
    f =ᵐ[μ] 0 := by
  apply BoostAtomicSupport.ae_zero_of_boost_period μ f (t - u) (sub_ne_zero.mpr htu)
  rw [shiftedReflection_comp] at hfixed
  filter_upwards [hfixed] with γ hγ
  simpa only [spectralFlow, flowPhase, mul_comm] using hγ

/-- Pointwise exact double-return fixedness is a special case of the
almost-everywhere obstruction. -/
-- Review role: MAIN | BoostReflectionClosure.ae_zero_of_double_return_fixed
theorem ae_zero_of_double_return_fixed (μ : Measure ℝ) [NoAtoms μ]
    (t u : ℝ) (htu : t ≠ u) (f : ℝ → ℂ)
    (hfixed : shiftedReflection t (shiftedReflection u f) = f) :
    f =ᵐ[μ] 0 := by
  apply ae_zero_of_double_return_ae μ t u htu f
  exact Filter.Eventually.of_forall (congrFun hfixed)

/-- Two distinct pointwise reflection fixedness conditions have only the
zero class in an atomless spectral representation. Pointwise hypotheses
avoid silently assuming that an arbitrary spectral measure is invariant
under frequency reflection. -/
-- Review role: MAIN | BoostReflectionClosure.ae_zero_of_two_reflections_fixed
theorem ae_zero_of_two_reflections_fixed (μ : Measure ℝ) [NoAtoms μ]
    (t u : ℝ) (htu : t ≠ u) (f : ℝ → ℂ)
    (ht : shiftedReflection t f = f) (hu : shiftedReflection u f = f) :
    f =ᵐ[μ] 0 := by
  apply ae_zero_of_double_return_fixed μ t u htu f
  rw [hu, ht]

/-- The reflection block on a formal frequency pair. At zero the two slots
coincide as frequencies, but the displayed fixed amplitudes agree. -/
-- Review role: SUPPORT | BoostReflectionClosure.bandReflection
def bandReflection (γ : ℝ) (v : ℂ × ℂ) : ℂ × ℂ :=
  (reflectionPhase γ * v.2, reflectionPhase (-γ) * v.1)

-- Review role: BRIDGE | BoostReflectionClosure.bandReflection_involutive
theorem bandReflection_involutive (γ : ℝ) (v : ℂ × ℂ) :
    bandReflection γ (bandReflection γ v) = v := by
  apply Prod.ext
  · simp only [bandReflection, ← mul_assoc, reflectionPhase_reversal, one_mul]
  · have h := reflectionPhase_reversal (-γ)
    simp only [neg_neg] at h
    simp only [bandReflection, ← mul_assoc, h, one_mul]

/-- Every real band has nonzero fixed paired amplitudes. This is not a claim
that a frequency-supported distribution is a normalizable eigenvector. -/
-- Review role: BRIDGE | BoostReflectionClosure.every_frequency_has_fixed_band
theorem every_frequency_has_fixed_band (γ : ℝ) :
    ∃ v : ℂ × ℂ, v ≠ 0 ∧ bandReflection γ v = v := by
  refine ⟨(reflectionPhase γ, 1), ?_, ?_⟩
  · intro h
    have h1 := congrArg Prod.snd h
    norm_num at h1
  · have h := reflectionPhase_reversal (-γ)
    simp only [neg_neg] at h
    exact Prod.ext (mul_one _) h

end Drk.FPL.BoostReflectionClosure
