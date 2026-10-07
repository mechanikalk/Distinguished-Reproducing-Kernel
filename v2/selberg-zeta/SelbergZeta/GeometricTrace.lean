import SelbergZeta.TwistedPeriodization
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
The geometric diagonal integral in (2.7), regrouped by conjugacy classes as in (2.8).
This module proves convergence and the exchanges of sums and integrals from an
absolute integral bound. It does not identify this integral with a spectral trace,
or replace the class sum by a centralizer fundamental-domain integral.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace SelbergZeta

/-- An absolute integral bound yields almost-everywhere absolute convergence. -/
theorem ae_summable_norm_of_integral {ι X E : Type*} [Countable ι]
    [MeasurableSpace X] [NormedAddCommGroup E] (μ : Measure X) (f : ι → X → E)
    (hi : ∀ i, Integrable (f i) μ)
    (hs : Summable fun i ↦ ∫ x, ‖f i x‖ ∂μ) :
    ∀ᵐ x ∂μ, Summable (fun i ↦ ‖f i x‖) := by
  have hm (i : ι) : AEMeasurable (fun x ↦ ‖f i x‖ₑ) μ :=
    (hi i).aestronglyMeasurable.enorm
  have hlin : (∫⁻ x, ∑' i, ‖f i x‖ₑ ∂μ) < ∞ := by
    rw [lintegral_tsum hm]
    simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (hi _)]
    exact hs.tsum_ofReal_lt_top
  filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hm) hlin.ne] with x hx
  simpa only [enorm_eq_nnnorm, ENNReal.coe_toReal, coe_nnnorm] using
    ENNReal.summable_toReal hx.ne

variable {G X n : Type*} [Group G] [Countable G] [MulAction G X]
    [MeasurableSpace X] [Fintype n] [DecidableEq n]

def geometricDiagonalIntegral (μ : Measure X) (D : Set X)
    (ρ : G →* Matrix.unitaryGroup n ℂ) (k : X → X → ℂ) : ℂ :=
  ∫ x in D, (twistedKernel ρ k x x).trace ∂μ

def conjugacyOrbitalSum (μ : Measure X) (D : Set X) (k : X → X → ℂ)
    (c : ConjClasses G) : ℂ :=
  ∑' g : {g : G // ConjClasses.mk g = c}, ∫ x in D, k x (g.1 • x) ∂μ

omit [Countable G] in
theorem summable_weighted_orbital_integrals (μ : Measure X) (D : Set X)
    (ρ : G →* Matrix.unitaryGroup n ℂ) (k : X → X → ℂ)
    (hs : Summable fun g : G ↦ ∫ x in D, ‖k x (g • x)‖ ∂μ) :
    Summable fun g : G ↦ ‖unitaryCharacter ρ g * (∫ x in D, k x (g • x) ∂μ)‖ := by
  apply (hs.mul_left (Fintype.card n : ℝ)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
  intro g
  rw [norm_mul]
  exact mul_le_mul (norm_unitaryCharacter_le ρ g) (norm_integral_le_integral_norm _)
    (norm_nonneg _) (Nat.cast_nonneg _)

/-- The matrix-valued periodization gives the absolutely convergent geometric sum (2.7). -/
theorem geometricDiagonalIntegral_eq_sum (μ : Measure X) (D : Set X)
    (ρ : G →* Matrix.unitaryGroup n ℂ) (k : X → X → ℂ)
    (hi : ∀ g : G, IntegrableOn (fun x ↦ k x (g • x)) D μ)
    (hs : Summable fun g : G ↦ ∫ x in D, ‖k x (g • x)‖ ∂μ) :
    geometricDiagonalIntegral μ D ρ k =
      ∑' g : G, unitaryCharacter ρ g * (∫ x in D, k x (g • x) ∂μ) := by
  have hai := ae_summable_norm_of_integral (μ.restrict D) (fun g x ↦ k x (g • x)) hi hs
  have hw : Summable (fun g : G ↦
      ∫ x in D, ‖unitaryCharacter ρ g * k x (g • x)‖ ∂μ) := by
    have h := (hs.mul_left (Fintype.card n : ℝ)).of_nonneg_of_le
      (fun g ↦ mul_nonneg (norm_nonneg (unitaryCharacter ρ g))
        (integral_nonneg (fun x ↦ norm_nonneg (k x (g • x)))))
      (fun g ↦ mul_le_mul_of_nonneg_right (norm_unitaryCharacter_le ρ g)
        (integral_nonneg (fun x ↦ norm_nonneg (k x (g • x)))))
    simpa only [norm_mul, integral_const_mul] using h
  calc
    _ = ∫ x in D, ∑' g : G, unitaryCharacter ρ g * k x (g • x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hai] with x hx
      simpa only [mul_comm] using trace_twistedKernel ρ k x x hx
    _ = ∑' g : G, ∫ x in D, unitaryCharacter ρ g * k x (g • x) ∂μ :=
      (integral_tsum_of_summable_integral_norm
        (fun g ↦ (hi g).const_mul (unitaryCharacter ρ g)) hw).symm
    _ = _ := by
      apply tsum_congr
      intro g
      exact integral_const_mul (unitaryCharacter ρ g) _

/-- Grouping by actual conjugacy classes, with the character factored out. -/
theorem geometricDiagonalIntegral_eq_conjugacy_sum (μ : Measure X) (D : Set X)
    (ρ : G →* Matrix.unitaryGroup n ℂ) (k : X → X → ℂ)
    (hi : ∀ g : G, IntegrableOn (fun x ↦ k x (g • x)) D μ)
    (hs : Summable fun g : G ↦ ∫ x in D, ‖k x (g • x)‖ ∂μ) :
    geometricDiagonalIntegral μ D ρ k =
      ∑' c : ConjClasses G, conjugacyCharacter ρ c * conjugacyOrbitalSum μ D k c := by
  rw [geometricDiagonalIntegral_eq_sum μ D ρ k hi hs]
  have h := ((summable_weighted_orbital_integrals μ D ρ k hs).of_norm.hasSum.tsum_fiberwise
    (ConjClasses.mk : G → ConjClasses G)).tsum_eq
  rw [← h]
  apply tsum_congr
  intro c
  change (∑' g : {g : G // ConjClasses.mk g = c},
    unitaryCharacter ρ g.1 * (∫ x in D, k x (g.1 • x) ∂μ)) = _
  have hc (g : {g : G // ConjClasses.mk g = c}) :
      unitaryCharacter ρ g.1 = conjugacyCharacter ρ c := by
    exact (conjugacyCharacter_mk ρ g.1).symm.trans
      (congrArg (conjugacyCharacter ρ) g.2)
  simp only [hc, tsum_mul_left, conjugacyOrbitalSum]

end SelbergZeta
