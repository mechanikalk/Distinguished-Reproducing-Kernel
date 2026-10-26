import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

/-!
# Countable resonance sets in a continuous boost spectral measure

These are measure-theoretic obstructions, not a definition of the boost or an
arithmetic identification. For any atomless spectral measure, a function
supported on a countable frequency set represents the zero vector. In
particular an exact nonzero-time recurrence of the usual spectral multiplier
does not create a nonzero discrete spectral sector inside the same measure.
No differentiability, eigenfunction regularity, or exchange of limits is used.
-/

noncomputable section

namespace Drk.FPL.BoostAtomicSupport

open MeasureTheory Filter

/-- An absolutely continuous spectral density has no point masses. -/
-- Review role: BRIDGE | BoostAtomicSupport.noAtoms_of_absolutelyContinuous
theorem noAtoms_of_absolutelyContinuous (μ : Measure ℝ)
    (hμ : μ ≪ volume) : NoAtoms μ := by
  exact ⟨fun x => hμ (measure_singleton x)⟩

/-- Countable spectral support is null for an atomless spectral measure.
The support condition may itself hold only almost everywhere. -/
-- Review role: MAIN | BoostAtomicSupport.ae_zero_of_countable_support
theorem ae_zero_of_countable_support (μ : Measure ℝ) [NoAtoms μ]
    (f : ℝ → ℂ) (S : Set ℝ) (hS : S.Countable)
    (hf : ∀ᵐ (x : ℝ) ∂μ, x ∉ S → f x = 0) :
    f =ᵐ[μ] 0 := by
  filter_upwards [hf, hS.ae_notMem μ] with x hx hnot
  exact hx hnot

/-- A multiplier can have a nonzero fixed vector only if its level set at
one is not null. Countability is a sufficient obstruction here. -/
-- Review role: MAIN | BoostAtomicSupport.ae_zero_of_countable_multiplier_fixed_set
theorem ae_zero_of_countable_multiplier_fixed_set
    (μ : Measure ℝ) [NoAtoms μ] (m f : ℝ → ℂ)
    (hcount : {x | m x = 1}.Countable)
    (hfixed : ∀ᵐ (x : ℝ) ∂μ, m x * f x = f x) :
    f =ᵐ[μ] 0 := by
  apply ae_zero_of_countable_support μ f {x | m x = 1} hcount
  filter_upwards [hfixed] with x hx hnot
  have hz : (m x - 1) * f x = 0 := by
    rw [sub_mul, one_mul, hx, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hnot)

/-- Multiplication by the real frequency has no nonzero eigenvectors for
an atomless measure. This applies to representatives in any associated Lp
space, including the domain of an unbounded multiplication operator. -/
-- Review role: MAIN | BoostAtomicSupport.ae_zero_of_frequency_eigenvalue
theorem ae_zero_of_frequency_eigenvalue
    (μ : Measure ℝ) [NoAtoms μ] (f : ℝ → ℂ) (eigenvalue : ℝ)
    (heigen : ∀ᵐ (x : ℝ) ∂μ, (x : ℂ) * f x = (eigenvalue : ℂ) * f x) :
    f =ᵐ[μ] 0 := by
  filter_upwards [heigen, μ.ae_ne eigenvalue] with x hx hne
  have hz : ((x : ℂ) - (eigenvalue : ℂ)) * f x = 0 := by
    rw [sub_mul, hx, sub_self]
  have hcast : (x : ℂ) ≠ (eigenvalue : ℂ) := by exact_mod_cast hne
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hcast)

/-- A real frequency is fixed by the time-T spectral multiplier precisely
when it lies on the usual integral resonance lattice. -/
-- Review role: BRIDGE | BoostAtomicSupport.exp_frequency_eq_one_iff
theorem exp_frequency_eq_one_iff (T x : ℝ) (hT : T ≠ 0) :
    Complex.exp (((T * x : ℝ) : ℂ) * Complex.I) = 1 ↔
      ∃ k : ℤ, x = (k : ℝ) * (2 * Real.pi) / T := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
    refine ⟨k, ?_⟩
    have him := congrArg Complex.im hk
    simp at him
    exact (eq_div_iff hT).mpr (by simpa [mul_comm] using him)
  · rintro ⟨k, rfl⟩
    apply Complex.exp_eq_one_iff.mpr
    refine ⟨k, ?_⟩
    have hr : T * ((k : ℝ) * (2 * Real.pi) / T) = (k : ℝ) * (2 * Real.pi) := by
      field_simp
    rw [hr]
    push_cast
    ring

/-- Nonzero-time boost recurrence has a countable frequency fixed set. -/
-- Review role: SUPPORT | BoostAtomicSupport.countable_exp_frequency_fixed_set
theorem countable_exp_frequency_fixed_set (T : ℝ) (hT : T ≠ 0) :
    {x : ℝ | Complex.exp (((T * x : ℝ) : ℂ) * Complex.I) = 1}.Countable := by
  apply (Set.countable_range (fun k : ℤ => (k : ℝ) * (2 * Real.pi) / T)).mono
  intro x hx
  obtain ⟨k, hk⟩ := (exp_frequency_eq_one_iff T x hT).mp hx
  exact ⟨k, hk.symm⟩

/-- Imposing a nonzero-time exact return on the unmodified continuous
spectral representation leaves only its zero vector. -/
-- Review role: MAIN | BoostAtomicSupport.ae_zero_of_boost_period
theorem ae_zero_of_boost_period
    (μ : Measure ℝ) [NoAtoms μ] (f : ℝ → ℂ) (T : ℝ) (hT : T ≠ 0)
    (hperiod : ∀ᵐ (x : ℝ) ∂μ,
      Complex.exp (((T * x : ℝ) : ℂ) * Complex.I) * f x = f x) :
    f =ᵐ[μ] 0 := by
  exact ae_zero_of_countable_multiplier_fixed_set μ _ f
    (countable_exp_frequency_fixed_set T hT) hperiod

/-- The same recurrence obstruction applies to every spectral measure
given by a density against real Lebesgue measure. -/
-- Review role: BRIDGE | BoostAtomicSupport.ae_zero_of_boost_period_of_absolutelyContinuous
theorem ae_zero_of_boost_period_of_absolutelyContinuous
    (μ : Measure ℝ) (hμ : μ ≪ volume) (f : ℝ → ℂ) (T : ℝ) (hT : T ≠ 0)
    (hperiod : ∀ᵐ (x : ℝ) ∂μ,
      Complex.exp (((T * x : ℝ) : ℂ) * Complex.I) * f x = f x) :
    f =ᵐ[μ] 0 := by
  letI := noAtoms_of_absolutelyContinuous μ hμ
  exact ae_zero_of_boost_period μ f T hT hperiod

end Drk.FPL.BoostAtomicSupport
